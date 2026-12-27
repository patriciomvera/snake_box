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
private def s2194715 : Store4 := (node (node (node (node (node (lf 548871) (lf 4228259887) (lf 1777815) (lf 3227907)) (node (lf 1695919) (lf 8120639529) (lf 53332622934048) (lf 3342701)) (node (lf 6241361941) (lf 9371806279240076607646) (lf 495455339820105770) (lf 16912449543)) (node (lf 56628540203047) (lf 6241755211) (lf 9372026984762366017742) (lf 131953610063926))) (node (node (lf 1105927) (lf 16040583343) (lf 52233044189211) (lf 3293455)) (node (lf 1677893651) (lf 34638576115755) (lf 876643) (lf 11275378728)) (node (lf 6375596059) (lf 4765294659) (lf 7584194637) (lf 737297)) (node (lf 1384489) (lf 15906611405) (lf 132507191877809) (lf 123158724870216))) (node (node (lf 7379382255801213173892) (lf 3959873587) (lf 53332555767837) (lf 3195179)) (node (lf 10671562903) (lf 8389107757) (lf 1892455) (lf 16107217008)) (node (lf 10625473221738958618640) (lf 12027628456416746422278) (lf 1135039063399170220) (lf 92369177608216)) (node (lf 96218878664867) (lf 14966972619) (lf 136904768684216) (lf 15435874394))) (node (node (lf 253969) (lf 34638307680295) (lf 69825498701903) (lf 3227975)) (node (lf 7969822190145161560200) (lf 69823216672799) (lf 136904835915977) (lf 13422362631)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 132507192090855) (lf 11274977320)) (node (lf 4094009381) (lf 132505178595529) (lf 69826438225983) (lf 139653412798566)))) (node (node (node (lf 1335429) (lf 7449468971) (lf 14966907031) (lf 3211529)) (node (lf 270353) (lf 12416639129) (lf 123710025212121) (lf 3252619)) (node (lf 14832345243) (lf 12819308721) (lf 130857723322538) (lf 10200743953)) (node (lf 96218610196643) (lf 6241755205) (lf 9372022478413690945710) (lf 109963645616186))) (node (node (lf 581639) (lf 11216124826914795126800) (lf 51683154018330) (lf 3227927)) (node (lf 1946361877) (lf 270248416591036442) (lf 6913024035) (lf 13422862408)) (node (lf 10805829787) (lf 4899512387) (lf 8389501005) (lf 15435874321)) (node (lf 252227970163572744) (lf 6376005711) (lf 1085498367919587536) (lf 136352864600136))) (node (node (lf 630801) (lf 3825623061) (lf 68725718556701) (lf 3244337)) (node (lf 1253401) (lf 12685107357) (lf 495452590436827174) (lf 16912523388)) (node (lf 10805813401) (lf 15503843527) (lf 69826572574823) (lf 10201235480)) (node (lf 129204361715875) (lf 8781650092566125297862) (lf 68726792364093) (lf 16912449626))) (node (node (lf 385055) (lf 104465954168998) (lf 12913153249393756454942) (lf 3244363)) (node (lf 10404224882845128286226) (lf 12819325087) (lf 136905372803241) (lf 737287)) (node (lf 2751766563) (lf 8560262142083443753096) (lf 140203907735783) (lf 128654135607336)) (node (lf 11611234469) (lf 132506252353741) (lf 69826371108926) (lf 139653681234026)))) (node (node (node (lf 73733) (lf 11879702699) (lf 15101272217) (lf 3244301)) (node (lf 1319057) (lf 136901614297241) (lf 123709622460577) (lf 1089543)) (node (lf 12684861589) (lf 12685025441) (lf 7584194667) (lf 12214255633)) (node (lf 127005338443943) (lf 13758980293) (lf 62129856716849) (lf 126456320278586))) (node (node (lf 1630343) (lf 11879686313) (lf 53332555816989) (lf 3277083)) (node (lf 83418980732527781374738436) (lf 855787295844155546) (lf 7315677221) (lf 1089626)) (node (lf 10671579287) (lf 5167980613) (lf 132507057873101) (lf 16107044881)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 1085498367650955440) (lf 15033172052))) (node (node (lf 1417361) (lf 4094107685) (lf 139103322218701) (lf 3277119)) (node (lf 252215324504653832) (lf 16980091053) (lf 130857454854342) (lf 1105937)) (node (lf 1335331) (lf 44535120453641) (lf 69826572574767) (lf 128653061865496)) (node (lf 1417261) (lf 62127843418185) (lf 68726725247036) (lf 131956428636256))) (node (node (lf 1302673) (lf 104465886920854) (lf 140202833862863) (lf 3211601)) (node (lf 1286173) (lf 17114325175) (lf 1080992019110232232) (lf 15435874311)) (node (lf 335909) (lf 58829979607107) (lf 140203907735727) (lf 139649252048936)) (node (lf 15906250925) (lf 8855446076609906966672) (lf 17114579134) (lf 138555109113976)))) (node (node (node (lf 1122437) (lf 11745452199) (lf 136904298930377) (lf 3162383)) (node (lf 1812111379) (lf 136901614182553) (lf 1013431976714698912) (lf 1187973)) (node (lf 4228128799) (lf 104466222612640) (lf 7315742765) (lf 13422362641)) (node (lf 127005875364007) (lf 14832771277) (lf 62129655382064) (lf 138550948364346))) (node (node (lf 79791760533807327459983364) (lf 450611) (lf 68725718605901) (lf 3211559)) (node (lf 30238650343447) (lf 4094124077) (lf 7248560164) (lf 15436128358)) (node (lf 14966841503) (lf 13691822212) (lf 139104396091597) (lf 16912449553)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 2039929) (lf 16643981396))) (node (node (lf 1417373) (lf 30789681315860) (lf 1826911) (lf 3195205)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 130857387475110) (lf 11275395112)) (node (lf 2886000675) (lf 43985364631560) (lf 69826438324271) (lf 139648178307096)) (node (lf 7315234859) (lf 101553901283135817486237712) (lf 16980345020) (lf 128658296356966))) (node (node (lf 1433735) (lf 8120639543) (lf 1144037465621381278) (lf 3277149)) (node (lf 2214830101) (lf 140200551866543) (lf 59930565173291) (lf 16107044871)) (node (lf 1368103) (lf 13826097355) (lf 140203773485263) (lf 12214550582)) (node (lf 8707709976289488486564) (lf 5704810516) (lf 3162371) (lf 8707709976289488486564))))) (node (node (node (node (lf 286739) (lf 7449485359) (lf 14967054535) (lf 3260675)) (node (lf 927837191354318982) (lf 8120639513) (lf 436900847076114464) (lf 3211631)) (node (lf 6241624093) (lf 12819341497) (lf 495455339819909162) (lf 16912539772)) (node (lf 88858040197222780681601030) (lf 5436448837) (lf 9372026984762366017710) (lf 136351656640566))) (node (node (lf 73735) (lf 8781505959783715651750) (lf 51683221266506) (lf 3326223)) (node (lf 46730922074131) (lf 34638576115739) (lf 811075) (lf 12214255621)) (node (lf 4228112407) (lf 5033730115) (lf 7584194605) (lf 1187930)) (node (lf 252227970163589156) (lf 1695823) (lf 132507057856689) (lf 126457259802696))) (node (node (lf 7379454313395251101828) (lf 3691405347) (lf 68725987057741) (lf 3309867)) (node (lf 12282175639) (lf 8389107741) (lf 61029808365607) (lf 16643981317)) (node (lf 10625756950164884652048) (lf 12027736546106338197510) (lf 1957999) (lf 100065759117336)) (node (lf 129204361732267) (lf 14966972615) (lf 136904768684216) (lf 15704342618))) (node (node (lf 385041) (lf 279253966913945638) (lf 69825498701855) (lf 3342663)) (node (lf 1269787) (lf 11732412989545260630046) (lf 136904835915945) (lf 13422878792)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 140203907735787) (lf 11275026472)) (node (lf 7315234853) (lf 132506252353743) (lf 8523726942) (lf 131957099724906)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 122060287819926) (lf 3227913)) (node (lf 401425) (lf 16711622839) (lf 123710025113761) (lf 3187075)) (node (lf 10805813397) (lf 12819243169) (lf 1071986469458493610) (lf 10201735192)) (node (lf 100616656707747) (lf 7315497029) (lf 1974385) (lf 12482936890))) (node (node (lf 1122439) (lf 11216124826914660876304) (lf 1810525) (lf 3277079)) (node (lf 46731190542357) (lf 279255615845777434) (lf 7181459523) (lf 688133)) (node (lf 10805829783) (lf 46734412128323) (lf 8389500973) (lf 15436226662)) (node (lf 101716168335525) (lf 7449747535) (lf 1085498367919587504) (lf 138551887888456))) (node (node (lf 630829) (lf 4094058533) (lf 105180088500219139439820828) (lf 3309873)) (node (lf 18143619768329) (lf 16980091067) (lf 56631426072614) (lf 17046683653)) (node (lf 15100813469) (lf 1035941177416278150) (lf 62129856897103) (lf 10201284632)) (node (lf 129205167055019) (lf 1712209) (lf 8389492828) (lf 17046683738))) (node (node (lf 647199) (lf 104465954168982) (lf 15101321423) (lf 3260747)) (node (lf 10404368998033204142098) (lf 17114325179) (lf 132506789159081) (lf 1106010)) (node (lf 303139) (lf 1663051) (lf 132507192058063) (lf 131952670539816)) (node (lf 15906218155) (lf 132506252353737) (lf 69826371108926) (lf 136355548954736)))) (node (node (node (lf 172037) (lf 11879702695) (lf 16711885001) (lf 3260685)) (node (lf 1450129) (lf 12416524441) (lf 1013431976714764496) (lf 1106053)) (node (lf 14832607389) (lf 12416589985) (lf 68727060930667) (lf 12215001142)) (node (lf 127005875314855) (lf 14832738507) (lf 62129789829200) (lf 128655343566906))) (node (node (lf 1122313) (lf 16174686381) (lf 51133398294605) (lf 3178785)) (node (lf 10470203524) (lf 103366643761306) (lf 6644342821) (lf 15033171973)) (node (lf 14966579355) (lf 5704851525) (lf 132507057873069) (lf 16107315312)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1085497268139327664) (lf 15435874388))) (node (node (lf 1679505) (lf 3825508373) (lf 139103322218653) (lf 3309887)) (node (lf 252219172996694024) (lf 16980091037) (lf 130857454854310) (lf 10200743943)) (node (lf 2617548835) (lf 44535120437257) (lf 69826438324327) (lf 131951596797976)) (node (lf 3288703019) (lf 62128917192781) (lf 139104127525053) (lf 136354475212896))) (node (node (lf 1433745) (lf 1515577) (lf 140202833862815) (lf 3342673)) (node (lf 2214830107) (lf 17114325167) (lf 1117024664621220008) (lf 15436144742)) (node (lf 368677) (lf 12175256455500821782594) (lf 140203773485287) (lf 102266795671606)) (node (lf 12684992677) (lf 51132995510293) (lf 140203706269886) (lf 139654620758136)))) (node (node (node (lf 1220741) (lf 16040452267) (lf 123709622395033) (lf 3211535)) (node (lf 3422724115) (lf 1116994424628641944) (lf 1013431976446263456) (lf 10200743941)) (node (lf 6375612447) (lf 104466222547104) (lf 68726792478797) (lf 13422960712)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 132507192107241) (lf 139650460008506))) (node (node (lf 79791760605864921497911300) (lf 483379) (lf 68725718605853) (lf 3227943)) (node (lf 10256524826167014998022) (lf 4094124061) (lf 6577225764) (lf 15704342533)) (node (lf 8191210140627843104918) (lf 1630279) (lf 139104396091565) (lf 16912621692)) (node (lf 1400875) (lf 14966989007) (lf 16712007896) (lf 16912449620))) (node (node (lf 1679517) (lf 32988704571412) (lf 53332690034767) (lf 3227973)) (node (lf 7969822190145161576596) (lf 69823216705583) (lf 136905372803303) (lf 12214255623)) (node (lf 3422871587) (lf 43985364615176) (lf 69826438291535) (lf 100066832859176)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 139104060407996) (lf 131956831289446))) (node (node (lf 1695879) (lf 66524279136297) (lf 1843297) (lf 3277151)) (node (lf 4093911069) (lf 140200551866527) (lf 61030076801099) (lf 16107233392)) (node (lf 30239321546787) (lf 15705145547) (lf 140203773485231) (lf 123157516910646)) (node (lf 1433647) (lf 50583239688212) (lf 3187075) (lf 1433647))))) (node (node (node (node (lf 548899) (lf 3154468903) (lf 14564253847) (lf 3350935)) (node (lf 1187857) (lf 66524279021593) (lf 53332622835744) (lf 3285391)) (node (lf 10805813403) (lf 12819341489) (lf 495454789460115498) (lf 17046683655)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 8855513644349823500462) (lf 138550679928886))) (node (node (lf 188423) (lf 1450033) (lf 51683221266458) (lf 3277077)) (node (lf 46731190509587) (lf 279256166205636650) (lf 811043) (lf 12214902838)) (node (lf 6375596055) (lf 6644342851) (lf 68727060930637) (lf 15033171985)) (node (lf 252224121671548936) (lf 5436465227) (lf 132507057660081) (lf 128656283091016))) (node (node (lf 237585) (lf 3691405331) (lf 68725987057693) (lf 3178801)) (node (lf 12282224791) (lf 11658900734477227884572) (lf 60480052543558) (lf 16644087928)) (node (lf 10805829785) (lf 13893181639) (lf 62129856929895) (lf 102264782405656)) (node (lf 129205167038635) (lf 16040714439) (lf 136904768684216) (lf 16107044954))) (node (node (lf 647185) (lf 279253966913945622) (lf 69825364451407) (lf 3162443)) (node (lf 50031738724379) (lf 12819325111) (lf 128108608430249) (lf 688135)) (node (lf 93469629776035) (lf 8560262138234951729288) (lf 132507192090831) (lf 123156577386536)) (node (lf 7315365933) (lf 123709085556937) (lf 8523726910) (lf 136355146301546)))) (node (node (node (lf 10872733828) (lf 7449468967) (lf 15101272265) (lf 3178765)) (node (lf 663569) (lf 101717107875993) (lf 123709890961569) (lf 3219847)) (node (lf 12684894365) (lf 12685090993) (lf 130857655943338) (lf 11274616849)) (node (lf 127004935774371) (lf 7315628109) (lf 62129856946257) (lf 12482986042))) (node (node (lf 1237127) (lf 11879702697) (lf 53332555817045) (lf 3195163)) (node (lf 5704458261) (lf 104466222637226) (lf 7181459491) (lf 1089620)) (node (lf 12819112095) (lf 5704818755) (lf 110016824881924623630434348) (lf 15704342545)) (node (lf 128104984289447) (lf 6375989323) (lf 8892402629997261095088) (lf 139651399532616))) (node (node (lf 9887797121271134814212) (lf 4094058517) (lf 105181121531399715726917660) (lf 3178813)) (node (lf 18143619751945) (lf 139100906021037) (lf 131407277777095) (lf 17046741118)) (node (lf 15100813465) (lf 1646665) (lf 62129856897071) (lf 123155503644696)) (node (lf 129205167022243) (lf 62127843434569) (lf 8389492796) (lf 126458870415456))) (node (node (lf 647215) (lf 101167352037526) (lf 17114603743) (lf 3293515)) (node (lf 102815008792731) (lf 12819292335) (lf 136904835670185) (lf 15033171975)) (node (lf 3020234789) (lf 58829979623499) (lf 132507192058031) (lf 136350717116456)) (node (lf 11879686309) (lf 8265082710607389065360) (lf 17114710238) (lf 138554572243056)))) (node (node (node (lf 303109) (lf 12819243183) (lf 14564270233) (lf 3293453)) (node (lf 1712273) (lf 16711622825) (lf 8302034753247350751392) (lf 1187845)) (node (lf 1302559) (lf 855787295642878112) (lf 8389501035) (lf 12482723857)) (node (lf 127005338427555) (lf 15906480331) (lf 62129789829168) (lf 131953878499386))) (node (node (lf 40134926082057) (lf 16174686377) (lf 68725718605909) (lf 3211553)) (node (lf 1237015) (lf 104466155389082) (lf 7315431461) (lf 15033475168)) (node (lf 12819095703) (lf 5704884293) (lf 139104127639757) (lf 16643981329)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 811059) (lf 15704342612))) (node (node (lf 1286277) (lf 32989107339300) (lf 123160135041180) (lf 3350935)) (node (lf 252219172996677640) (lf 1135011022429847708) (lf 127558852591782) (lf 10201653272)) (node (lf 2885984291) (lf 43985364631620) (lf 61030076833871) (lf 136349643374616)) (node (lf 3020251173) (lf 62128917192777) (lf 16980476124) (lf 138553498501216))) (node (node (lf 1695889) (lf 3825655849) (lf 17114587343) (lf 3178845)) (node (lf 1946378261) (lf 17114325151) (lf 1925227) (lf 15704342535)) (node (lf 94569074278532) (lf 12175328513094859710530) (lf 131407411994831) (lf 109963377180726)) (node (lf 15906218149) (lf 6174711876) (lf 140203706269886) (lf 139654889193596)))) (node (node (node (lf 1351813) (lf 12819226791) (lf 136904298930329) (lf 3244303)) (node (lf 1812127763) (lf 1531963) (lf 1013430876934635680) (lf 10201636888)) (node (lf 2080595991) (lf 104465954111648) (lf 68726792478765) (lf 688145)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 132507192107217) (lf 13422461000))) (node (node (lf 110512261243017) (lf 417827) (lf 53332555767885) (lf 3309863)) (node (lf 10256632915856606773254) (lf 8389107771) (lf 59380205125668) (lf 15704563818)) (node (lf 1318945) (lf 56629748359235) (lf 1080994218401956012) (lf 17046683665)) (node (lf 10994520702001000833058) (lf 16040730831) (lf 16712007864) (lf 17046683732))) (node (node (lf 1679533) (lf 32989107224596) (lf 69825498701915) (lf 3342661)) (node (lf 7969822186296669536392) (lf 69823216705567) (lf 132506789404873) (lf 12214919222)) (node (lf 6644129827) (lf 128107132035271) (lf 69826438291503) (lf 102265856147496)) (node (lf 4094042157) (lf 123709085573325) (lf 139104060407996) (lf 136354877866086))) (node (node (lf 1433759) (lf 66524279136281) (lf 53332555735073) (lf 3318163)) (node (lf 6241394717) (lf 140200551833775) (lf 61030076801067) (lf 16643981319)) (node (lf 56628540153895) (lf 1679437) (lf 140203773452495) (lf 126456051843126)) (node (lf 3288719403) (lf 1827033) (lf 3195139) (lf 3288719403))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243499) (lf 1827015) (lf 3178761)) (node (lf 139273) (lf 12416639145) (lf 53332488618016) (lf 3309935)) (node (lf 12684861595) (lf 12819341473) (lf 130857723322570) (lf 17046757502)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 9372026984762365821102) (lf 139650191573046))) (node (node (lf 319495) (lf 11215841098488869093392) (lf 50583642390554) (lf 3211543)) (node (lf 5704425491) (lf 279256166205636634) (lf 7181492323) (lf 12483338298)) (node (lf 6375858207) (lf 1613893) (lf 68727060930605) (lf 15033573472)) (node (lf 252227970163589128) (lf 5436465223) (lf 132506789224625) (lf 131954818023496))) (node (node (lf 368657) (lf 3959840803) (lf 68725718556749) (lf 3211569)) (node (lf 819742003801809030) (lf 12685107373) (lf 60480052543526) (lf 16912449541)) (node (lf 15100813471) (lf 15503794375) (lf 69826572574827) (lf 109961363914776)) (node (lf 102816082649251) (lf 16040845519) (lf 2072701) (lf 16643981402))) (node (node (lf 647175) (lf 252231819058266134) (lf 69825364451359) (lf 3195211)) (node (lf 50031738707987) (lf 12819325103) (lf 136905372803273) (lf 1106004)) (node (lf 1351717) (lf 8560262142083443769480) (lf 132507192090799) (lf 126455112319016)) (node (lf 11879686315) (lf 132505178579145) (lf 8523595838) (lf 138554169589866)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 16711950553) (lf 3195149)) (node (lf 1187977) (lf 136901614297257) (lf 123709890896033) (lf 1105925)) (node (lf 14832378013) (lf 12685090977) (lf 1941613) (lf 11275477032)) (node (lf 100617059377319) (lf 14027432139) (lf 62129856946225) (lf 123157785346106))) (node (node (lf 1368199) (lf 16174686383) (lf 68725987057755) (lf 3244315)) (node (lf 5704491029) (lf 104466222637210) (lf 7315677253) (lf 737285)) (node (lf 14966595743) (lf 46734412161093) (lf 139104396091627) (lf 15704662122)) (node (lf 128104984289445) (lf 7449731147) (lf 1085498367919390896) (lf 737364))) (node (node (lf 1286289) (lf 3422855189) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 252219172996694036) (lf 139100906021021) (lf 128108608413863) (lf 1187847)) (node (lf 8264866511433774596240) (lf 44535120453701) (lf 69826572574799) (lf 126454038577176)) (node (lf 1053937981860438178) (lf 62128917192783) (lf 8389361724) (lf 128657893703776))) (node (node (lf 9961593105864873607174) (lf 855785096552431766) (lf 15101321375) (lf 3178833)) (node (lf 10604478619) (lf 12819292319) (lf 1117024664621465800) (lf 15033491552)) (node (lf 3020234789) (lf 58829979639883) (lf 140203907735759) (lf 138549740404776)) (node (lf 12685025453) (lf 8855378520966094717072) (lf 17114710206) (lf 139654083887216)))) (node (node (node (lf 565253) (lf 16040468655) (lf 16711884953) (lf 3326221)) (node (lf 1543675923) (lf 16711622809) (lf 1013431976714764448) (lf 1089553)) (node (lf 2214846487) (lf 104466222612656) (lf 7315742797) (lf 12483436602)) (node (lf 127005875298467) (lf 14027432133) (lf 62129789599792) (lf 136351925076026))) (node (node (lf 79790579942186610048679940) (lf 8855234388183685070992) (lf 51133398294557) (lf 3277089)) (node (lf 30238247673875) (lf 1548349) (lf 7248560196) (lf 15435874309)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 139104127639725) (lf 16644186232)) (node (lf 8560118009301034123400) (lf 14027448523) (lf 802866) (lf 16107044948))) (node (node (lf 1679493) (lf 32989107339284) (lf 138553297830044) (lf 3178821)) (node (lf 6789122479188201341064) (lf 1564735) (lf 1071984270166769830) (lf 11274616839)) (node (lf 3422855203) (lf 40136872591368) (lf 69826438324303) (lf 138548666662936)) (node (lf 4094009387) (lf 101553310987325458780586000) (lf 16980476092) (lf 139653010145376))) (node (node (lf 1302663) (lf 3825655833) (lf 17114587295) (lf 3195229)) (node (lf 4093878299) (lf 140200551866551) (lf 61030211084363) (lf 15704580202)) (node (lf 94569275629700) (lf 129206509478091) (lf 131407411994799) (lf 12214501430)) (node (lf 15906349229) (lf 6174711828) (lf 140203706269886) (lf 15906349229)))) (node (node (node (lf 1613957) (lf 16040452263) (lf 136903761928345) (lf 3260687)) (node (lf 1220629) (lf 34638710399003) (lf 843875) (lf 11274616837)) (node (lf 4228112411) (lf 103366442483872) (lf 8389533805) (lf 1187924)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 132507192107185) (lf 13422510152))) (node (node (lf 6198790635083801870468) (lf 417811) (lf 68725987057749) (lf 3162411)) (node (lf 100615985504407) (lf 68723570860077) (lf 7248314404) (lf 16107044869)) (node (lf 53328528793625) (lf 56630151028807) (lf 1135037413930401964) (lf 17046839422)) (node (lf 10994736874783114616866) (lf 13893198023) (lf 16711876792) (lf 15033172058))) (node (node (lf 918828892453732484) (lf 1499191) (lf 53332690034719) (lf 3211591)) (node (lf 7969822190145161576584) (lf 69823216672815) (lf 132506789404841) (lf 12483354682)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 109962437656616)) (node (lf 7315267629) (lf 123709085573321) (lf 2089087) (lf 138553901154406))) (node (node (lf 1695903) (lf 3825541145) (lf 53332622934096) (lf 3244397)) (node (lf 4093878293) (lf 140200551833759) (lf 495455339820105802) (lf 16644104312)) (node (lf 56628540137507) (lf 5167996997) (lf 140203773452463) (lf 128655075131446)) (node (lf 3288719399) (lf 1777863) (lf 3219847) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba3fbc18d09a9 0x1fee2ff87f98c36 0x1bc2fe868d0c35 0xccc3d047fd800e) (w 0x200616c85e48fff 0x14d629b853500bd 0x200e30c868b0cdd 0x1342fc868b0c19)) (q (w 0x1a403c007100b 0x17ec05385f98bf2 0x202e0c882229013 0x134406c5ff0c1d) (w 0x17a408c61b101f 0x142428681f7072a 0x205616785349027 0x201600381731009))) (q (q (w 0x1ec240bc5fd000d 0x5f413147ff8ffe 0x206e04f83f69033 0x17b240ec0ad0e99) (w 0xbe4041481f8ade 0xe542ea482185f6 0x20962a287cc9047 0x20a282c4a10a09)) (q (w 0x15ac04148278442 0x128428885009053 0x20b60e6850c9057 0x6f2413c3c5104d) (w 0x128c00341fd83fa 0x208a417c5ff0bfa 0x149c02648238726 0x127c25c48318a4a)))) (q (q (q (w 0x20d619984ba9067 0x20de11c827504b1 0x20e611d82bd04a9 0x198241dc4a70b6d) (w 0x440d446618d12 0xd1c26a483d802a 0x210614585be907f 0x210e00a801304b1)) (q (w 0x18ea422c28b0b79 0x127c25d463b8d12 0x1adc00b8015108f 0x212e21785ce9093) (w 0x17a426c5490bc9 0x8d40db484f85a2 0x8d418f4851852a 0x215622e85e690a7))) (q (q (w 0x4c42bc23904b1 0x104c2dd4859802a 0x217622c85e690b7 0x217e00b801307f1) (w 0x103c2dd48618d56 0x219614a85bc90c7 0x8d418e486789c6 0x21ae16582ae90d3)) (q (w 0x18b2436c51f1065 0x11d4041462d8d1a 0x21c615b85d890df 0x21ce2f383b50bc9) (w 0x16ea43ac3470815 0x14ec02f487789ce 0x21ee22c85e290f3 0x121443ec3ab0bc5))))) (q (q (q (q (w 0x136c2dd487f88c2 0x220e10e80829103 0x1342442c55d0bc9 0x15f42f64887868e) (w 0x134a445c4751113 0xb94135488d8326 0x127c2a484c6911f 0x224e24f84ca9123)) (q (w 0x21e244ac49f0989 0x14e42d948978a72 0x17a623085e89133 0x178a44dc55b0bc5) (w 0x1164242489d8a92 0x228628f85ca913f 0xa9a451c3d50909 0x181431148a5857a))) (q (q (w 0x8b418a460580de 0x229e0e6800c8c47 0xea443e48a9855a 0x22ae28f85cc90fb) (w 0xb8c30f86850ca1 0x5e4269465180de 0x22be28a86ba915b 0x1362458c19704d9)) (q (w 0x150c2f148b382f2 0x22de2b584d0916b 0x179245cc14d01bd 0x62c13648bb8a86) (w 0x16cc10b85a8917b 0x216613c8858917f 0x21e2460c235062d 0x20a243cc10f0742)))) (q (q (q (w 0x106c24d48298ada 0x22e614988b89187 0x16c2462c2f10be1 0x17d2463c56f07c2) (w 0xc6a2fac2f30ae2 0x352464c12b026a 0x1762465c27f006a 0xe7419c48cd85a6)) (q (w 0x104c20787a0919f 0x17c229853e91a3 0xd2445b453f8742 0x52c2298496916f) (w 0x2356143826891a7 0x235e2b6819509a5 0x6da427c2d3109d 0x236e14388d98326))) (q (q (w 0x19921c8c3910671 0x19f434346658d16 0x2376037855f0c42 0x172a46fc333096d) (w 0x2b412b48e18a26 0x2396178831c91c7 0x17ec2fc48e78e26 0x17ee3fd860e8bf3)) (q (w 0xfda3fdc43f0b95 0x237c38d48e9815a 0x23b6175831a91d7 0x1322477c60d0099) (w 0xd8c2a181790676 0x23c27585b10366 0x17ba0d9c0950126 0xccc38f44c985e2)))))) (q (q (q (q (q (w 0xc9c0d988f18e36 0x59c39784a1096e 0x10ac1fa871e8367 0x23d6054825691e7) (w 0x24c048827911cd 0x1cec47985d491cf 0x6cc2878515096a 0x8e413241b38e5e)) (q (w 0x214323822691e7 0x40c1fb48f783fe 0xcdc11f80a504ae 0x183c32c8007009a) (w 0x9cc47b85ff0bfa 0xc841c1834f0362 0x13142c9859502f2 0x24c0478085098e))) (q (q (w 0x2960d086cf0d2a 0x29232cc41311e1 0x131c2ca815303b6 0x14442a28167096e) (w 0x1cbc25081b30e66 0x6ce11c8266814b 0x1ba478c2b70629 0xcb440b48119022)) (q (w 0x237c38f45ff8bfe 0x9cc0d948178e36 0x13941a383628367 0x17f247bc095011e) (w 0x23dc40b45fd8d1a 0x12d4193872b0942 0x1cca40bc0a50e5e 0x128426f84b70a22)))) (q (q (q (w 0x128428884b691ef 0x24c28785b291f3 0x23dc25084b7012a 0x205c39788f90e66) (w 0x16da052c0a50e56 0x14542e648178482 0x23ee28785dc91ef 0x29605281710e1d)) (q (w 0x131a47ec331096d 0x64c0d848ff8aa6 0x1662480c093011e 0xf542c9490387aa) (w 0x241e25084b8920b 0x1352484c5470bc5 0x65c26c490b832e 0x243e09f8484921b))) (q (q (w 0x179a488c0a50971 0xadc12a491385ae 0x245e19983f4922b 0x24c2b1852f0b5d) (w 0x143c25c4919812a 0x24760b882589237 0x97248fc171108d 0x8e42db492182e2)) (q (w 0x14c02784569247 0x249e06180de924b 0x13ec2a185070e5d 0x108c2db85e306d6) (w 0xa2406f492988b2 0x24ae048808f0186 0x10ac49588e90e15 0x174c489831a9257))))) (q (q (q (q (w 0x10ac04980911252 0x8e4391892508b2 0x1c7c244892b0e26 0x5c425f44898e7e) (w 0x24a60b88254924b 0x131a495c3d508fd 0x2b412c492d82fa 0x24c620985c0925f)) (q (w 0x25404984db0b61 0x13c24484549267 0x11b422a448980a6 0x1226029804f0912) (w 0x17ba49ac1711065 0xb5c2f749378a86 0x24ee28785d69273 0x239249ec23904a9))) (q (q (w 0x1702472c0930122 0xb9438b493f8516 0x250e16b831c9283 0x16ba4a2c2bd0b9d) (w 0x251e2e585430a1e 0x16ba4a4c50f0b95 0x173a4a5c72f0ac6 0x2d4132494d8856)) (q (w 0x254616c85e6929f 0x5024a9c5530bc5 0x1bc30f86850c6e 0x13c029845492ab) (w 0x239e13988e692af 0x241a30ec61d00dd 0x245c38d49598a22 0x10ac4ab840d0e3e)))) (q (q (q (w 0x256e01a81a492af 0x14542d685610e5d 0x257604a80930a1e 0x17b24afc49f0b6d) (w 0x126c22a49618ad2 0x244027805312ae 0x1792029c489012a 0xccc1aa495785ae)) (q (w 0xfea4b2c3d512c7 0x5e446a49678666 0x25ae28f88de92d3 0xc6a4b6c5730bd9) (w 0x147c2c9496f85ae 0x25ce07d848092e3 0x17924bac2d7129d 0x5c441b496f92de))) (q (q (w 0x148c25c4837815a 0x25e617b827092ef 0x25724bdc23b04a9 0x1a2c30c497d89ba) (w 0x127c25087d892ff 0x1e2c40b87769303 0x225c2f882cf05fe 0x1ab404185d508ee)) (q (w 0x26042b8856f0dce 0x1d1a4c1c5690ac6 0x260446f82b711c6 0x9cc28785690ac6) (w 0x26162ea859b0b7a 0xbfc4c3c4770be1 0x1b7c3b9808305ff 0x20c41089869313))))))) (q (q (q (q (q (q (w 0xbc4bc86dc9043 0x25e64c48821005a 0x12f24c4c2cb0bb1 0x166c2dd8659014a) (w 0x296287872f0942 0x1cac27489350e1d 0x143c05289330b62 0x25402989190baa)) (q (w 0xe642d740a58126 0x1a4c44b805f0baa 0xb4416983050106 0x8e43b944bd85e6) (w 0x11dc25e46598476 0x2942f685ef08ea 0x24ce4c28982897b 0x25e611d823912f1))) (q (q (w 0x24ca432c4e910c9 0x17542cd85bb082e 0x12f42b7857112f2 0x9d44944933814a) (w 0xbd404186dd0db2 0x25e415b85f1118a 0x260e052856f0ae2 0x20c37189170dcd)) (q (w 0x2944c18477130b 0x219425e85710ade 0x21da25ec9330856 0xbcc4c248778826) (w 0x17b42f7847508ee 0x10ac05285bb0b36 0x21dc25e85d70bb2 0x24ce4bc85b68b37)))) (q (q (q (w 0x17ba4bcc4751302 0x26162b8898385e6 0x26144bc881f1265 0x100c26849339302) (w 0x15a44b084db12f3 0x175c29780a51266 0x2962cd8877097a 0x17ba25ec475103d)) (q (w 0x220a2cdc57105f2 0x127c46f481f805e 0x24ce1cd83ec9107 0x262e17780bf04d5) (w 0x2636228845300bd 0x25ce22289730b9d 0x14f602d80590a79 0xa9a4c7c19704e1))) (q (q (w 0x9a24c8c24105b2 0x41c40949938326 0x131a4cac2b5055a 0xfac2d84997893e) (w 0x9a40c5800c9333 0x266e37386ad050e 0x24c24cec4ed0b85 0xadc2e6493189da)) (q (w 0x4a4082814e933f 0x268621788a08253 0x21ea4d1c7b10f5e 0x9842db49a58a92) (w 0x89415b8316934f 0x26a628f85950b9a 0x1eea4d5c16704a9 0x73415649a39346))))) (q (q (q (q (w 0x26be22e85e2935b 0x1ba4d1c9a30f6d 0x1eba401c3d91006 0xb240a749b1885e) (w 0x20841168317063a 0x17c41e3847708da 0x150c43d49b38bde 0x26de0bc8266936b)) (q (w 0xd1c27287f70019 0x15cc2fb49b98f66 0x26f619d84d09377 0x5d24dfc1630559) (w 0x14443da416182c2 0xb2c4c685da9383 0x271616585d69387 0xadc4d549c78f76))) (q (q (w 0x95a4d5c3170372 0x257a4e4c2b7013e 0x266c3bb89cb8472 0x8040ff8262939b) (w 0x196e344865a939f 0x2036026880d0c8d 0x1a4e8c83b0f65 0x274e30485fd8bfa)) (q (w 0x27561a384e509a1 0x26e24ebc14b0635 0x26e637386ad139a 0x1ef42a488670f65) (w 0x17a4e6c5430bde 0x16c416482c70736 0x13a411a85ab062e 0x1ab42a189cd0f6e)))) (q (q (q (w 0x25c24e6c2950e3e 0x8942cb497187aa 0x276e20b85be93b3 0x43c02f49dd852a) (w 0xc5c18c81f10742 0x277e16585d70bb2 0x1ec44f0c40f0b7d 0xa544ef87bb12e2)) (q (w 0x1ab44dc879d139a 0x13a42de49718e3e 0x25c614a89710f6e 0x16542e682c1044d) (w 0x16ac1cd85b0939b 0x124624885b293bf 0x204a4f1c5130b99 0x1c7c35682c9114e))) (q (q (w 0x1ed445488a78dce 0x1b9c35685430a8e 0x279607782ae9153 0x1856026867d0c29) (w 0xb0c16083d11019 0x20362e68593139a 0x173c4e6c10104ad 0xb7c40849e78586)) (q (w 0x2a4161825693d3 0x89c1e685968153 0x1a3430c864700de 0x20c4306860f0d16) (w 0xb8440685270152 0x20c2406c5e505be 0x118c2f345fb8bf6 0x98a4f6c2e113d7)))))) (q (q (q (q (q (w 0x1324f7c20f041a 0x172c16182c10886 0xb0c2e749f18b9a 0x1324fac44513e7) (w 0x27c44fbc5290a56 0x1bc30d868d0c1e 0x1c7435586e510fe 0x8e413c89ef13da)) (q (w 0x4f424349f993ea 0x32c4db84d293f7 0xecc3d9835909be 0x27bc23e806f0ab6) (w 0x27b4372854313f2 0x1a2c30c85cb0472 0x1aac38e89f10c1a 0xb7c230806e88fb))) (q (q (w 0x186423e85e50bc6 0x1b944f8860d0d16 0x11f64f6871d0d56 0x186c346860f13ed) (w 0x1aac372860d80de 0x8e44f789f50e3a 0x17240668256936f 0xeac1d9847f06b2)) (q (w 0x27b44fc89b708c2 0x118430640cd8472 0x3342f285e305be 0x27b438e86ab0dca) (w 0x11f623e80cd93ea 0x12142a184590be5 0x227a306c3d50b2e 0x150c18e85f3027a)))) (q (q (q (w 0xf544818593044a 0x8d44cf8316913f 0x26e43ce889f0f6e 0x4f430687b6913f) (w 0xc5c18c8225046a 0x1eec28f889e8c1b 0x26e43ce860d0596 0x17c42cd886e8c1b)) (q (w 0x8d418e89b3028a 0x1b9c38f860d0f6e 0x21be23685f08c1b 0x1ec244fc9c30f75) (w 0x1836306890390de 0x183c4e380a91061 0x273c11386470d1a 0x164c2cb850f03be))) (q (q (w 0x1d2438e86ab07aa 0x11d4410499f8472 0x267c3db85f10b36 0x24dc373871f0342) (w 0xa4c4cd877704e6 0x26e43ce87bd0c1a 0x121a306c7bd1206 0xb2c09e87bb1362)) (q (w 0x17ea410c317063a 0x11522fdc9ed13ea 0x176c18c810f0726 0x141c2fd87bb0596) (w 0x208411285990a1e 0x15442a785470f6a 0x1c7435586e50a86 0x1e741ea847b0c1a))))) (q (q (q (q (w 0x20864cd87771372 0x1eec24284610bf5 0xc5c18e82cb027a 0x164c2cb8225139e) (w 0xf5411c82791042 0x183438e86ab0dca 0x25c43dc89b90f3a 0x1ba2fdc99b0eee)) (q (w 0x21fc4f4482192fe 0x78c4f689f50bca 0x27e412a85cd06fa 0x1eec02f823904f2) (w 0xb2c16482c7027a 0x8d418b831d056e 0x1c7c35685fb0f6e 0x1ddc38e86ab0dca))) (q (q (w 0x25c43dc860d1336 0x17ee1a483c883c7 0x151c3da837708d6 0x240e3d983dd0a86) (w 0x1ed42a188a7062d 0x20a453c60d0a8e 0x52c0a3805f1206 0x1ab42e682b70632)) (q (w 0x147c2a486e70e3e 0x229c118822d0c1a 0x14d2481c1e30f62 0x263418c85db0296) (w 0x8c448187bb0596 0x1ab42a387b5114e 0x78c3d8860d0e3e 0xb2c4d487ba914f)))) (q (q (q (w 0x173a481c8a7062e 0x279c418497f8202 0x1bc30d868d0c1e 0x8e42f282df05c2) (w 0xf34287889f04f2 0x89411885970b2a 0x1c7c35688a71206 0x1e7438e86ab0dca)) (q (w 0x18344cd87771372 0x78c3d889710f72 0x5e425884c69063 0x16bc0d887b30a86) (w 0x26ac287816709be 0x9e41f485cd04aa 0x1eec02f80410472 0xb2c16482c7029a))) (q (q (w 0x8d418b831d056e 0x78c3d888310f6e 0x26e4373871f0d5a 0x266c3bb89710f72) (w 0x20c6454860c83c7 0xab2406c2391019 0x14d42eb489f838a 0x7740ed8254914f)) (q (w 0x18643458645044e 0x164c4e783cd00de 0x49c28882390b2a 0x1c7437289090bca) (w 0x894287859483b7 0x52c229831b0bb6 0x1ec40ed87b5114e 0x20343dd82cb133e)))))))) (q (q (q (q (q (q (q (w 0x1b9438f86ad1062 0x18340d0871d0d56 0x1d244cd877704e6 0x26e43ce81e30526) (w 0x14c4299805e83b7 0xfa40e2805e879b 0x18661e685af055a 0x17c04181eb1015)) (q (w 0x16c44ef85ab07c6 0x18643da480b89be 0x51c40587b30aa6 0x4f44fc87b10296) (w 0x1b9c38f86ad0636 0x25c43dc899b0eee 0x76c3db82350c1a 0xfa43d8480d8a86))) (q (q (w 0x17c28780cd0b5e 0xadc16482c70b9a 0x183438f86ad101a 0x1d244cd877704e6) (w 0x26e43ce81e30526 0x1edc11a89710f72 0x1762066c54303b6 0xc6c406c5d710f2)) (q (w 0x334418c7bb0596 0x1edc11a871f0d5a 0x11f43db40cd83b6 0x159c2b2808288fb) (w 0x1ed441489d090f3 0x8e4373871f10f2 0x186441d87b49053 0x202c3d9871f0d5a)))) (q (q (q (w 0xc6c0a581471052 0x8e4373871f0d5a 0x1edc11a847d0f62 0x9cc149874903b6) (w 0x25c43dc860d03c6 0x266c3bb89b90f3a 0x202e1f484988c33 0xb1c2e7805f0856)) (q (w 0x186415b82c9061e 0x178c22c847d0f62 0x9cc306871f0d5a 0xa4c3a4899b0eee) (w 0x1ee44dc879d03c6 0x3340ed87b712e2 0x76c3db82351062 0xaba066c71f0d5a))) (q (q (w 0x146c02641db8266 0x1a3430789f10a3a 0x27d42ab806f0c36 0x416082831883c7) (w 0xd7a23ec03d01c1 0x164a1afc347081a 0x1ab4006460d870a 0x13640c6860f8dce)) (q (w 0xb9c17480830692 0x98a30cc6e70e3e 0xef42d9461b82f2 0xeec2d843bd8b56) (w 0x52418f46e7878e 0x20c629785d69053 0x1ddc11c895f0f65 0x22a606682e510f3))))) (q (q (q (q (w 0x22a406685430c31 0xbac3de82d70bca 0xd2426c40cd819a 0xe4600f83908c33) (w 0x5d2094c0910251 0x7c19c4175803a 0x676017819c8673 0x5da0cfc02f033d)) (q (w 0xbc0cd4177803a 0x31e01680c68337 0x53a413c031104d 0x74c0fe414f8122) (w 0x106015804083a7 0x8da01fc02b007d 0x6c05941fd8126 0x8de04a83ee8167))) (q (q (w 0xfb21f7c09507e1 0xac02143ed812a 0xd2e018834a8087 0x24ca1f8c01f119d) (w 0x7a40b048a9812a 0xee008803a82c3 0xf6a1ecc08d07b1 0x4401b43db811a)) (q (w 0xe60088038806f 0xcda1ebc08d07ad 0xa41a14337802e 0xd0601483408687) (w 0x60a0c3c027030d 0x9c0c24183804e 0x2f601280bc830b 0x2c2113c08b044d)))) (q (q (q (w 0x2240a140b18026 0x50604481408287 0x8a2115c08b0455 0x9405d42298116) (w 0x2ee144898a804b 0x16da406c0911019 0x180400348cf8942 0x1e30180068c03)) (q (w 0x132301c6130099 0x185c02646118c22 0x184e30f806e809b 0x18fa037c62100dd) (w 0x1a3432046178d16 0x188634686668c3f 0x182a31fc68d0ced 0x1a24314460b8d12))) (q (q (w 0x180634486008c53 0x1a320c6850cd5 0x1a1430140078d0a 0x184e34286128c07) (w 0x1ba333c67d0cd9 0x1954026406f8cfa 0xb6016800c809b 0x3203dc07b0019)) (q (w 0x8400646558d1e 0xae015800c8043 0x32017c02f0019 0x1dc00640318062) (w 0x1e603c800c80ef 0x32335c6d10019 0x1b7c006466d8dd6 0x19f636c800c8cef)))))) (q (q (q (q (q (w 0x32342c6f30019 0x1b8c00646898daa 0x1a3637b800c8d17 0x32347c7070019) (w 0x1bbc00646d18dfe 0x1b66381800c8dab 0x3236ec6dd0019 0x2c041400d8df6)) (q (w 0x20e34980828017 0xda01dc0230075 0x8c01c40378046 0xee043803a8073) (w 0xe201bc087006d 0x640204039810e 0xfe00c803e8083 0x582021c0190085))) (q (q (w 0x3c32a4161803a 0x8634880208cab 0x19aa015c0190055 0x1a64041466b8d2e) (w 0x1a4e172886a8107 0x19da336c6b10cd9 0x1a8433e46778d4e 0x1a1635c86848cfb)) (q (w 0x1a2a344c69d0d11 0x1af4346468b8d52 0x1a3e366868e8d1b 0x1b5234cc6c50da1) (w 0x1b2436c46b18d6a 0x1b4635286dc8d93 0x20ca006c6c10019 0x7ac28646d582de)))) (q (q (q (w 0x5c441c46d98a0e 0x141c36c85408dbb 0xc401784d88dbf 0x19b421786b08dc7) (w 0x7c40f385088dd7 0x1b743cb46ef83fa 0x23c02146f38eda 0x1bee41287ce8def)) (q (w 0x1f8a37fc07d08f1 0x12da381c51f0a2a 0x151427f47078942 0x1e04484877e904b) (w 0x14543f4486b92a2 0x1f3c21787c29207 0x23fe25388fe9267 0x25c63a289510e85))) (q (q (w 0x1e0c3cb89510fe5 0x266e0ca84d89317 0x267e10d821f02c9 0x26a614280350351) (w 0x1d024d5c5150efd 0x1d0a13dc27d04f6 0x9ee13d875b050a 0x20424b8c9710eb1)) (q (w 0x26524d9c3d3079e 0x70c2854995839a 0x26de12082628387 0x26e614082790eb5) (w 0x11fc04c83a50ff9 0x109421184a3094a 0xb6c21685b707ee 0x1a7c38685e705ba))))) (q (q (q (q (w 0xadc4bd43a58dae 0x270e240813d0632 0x18dc0a080f30849 0x11fc240887d0c26) (w 0x1d343a580f3885a 0x24724e3c6d30e12 0x127c3d949cf815a 0x27c619a83f493d3)) (q (w 0x17e447789f7887a 0x129405780a70572 0x16dc12c897b0946 0x190431b49f98476) (w 0x18da320c14106ea 0x18724fec1410c06 0xb4c29a46298c52 0x16fa4ffc5d50bb2))) (q (q (w 0x8ec2db4a01852e 0x1f042b987c29407 0x27e2502c49f0942 0x1f1c4fcc1710502) (w 0x1abc37487210ec6 0x1c8c005866c8dd3 0x23404484848e47 0x282627085ba940f)) (q (w 0x16f2073c0e7100d 0xb6c4084a0b89b6 0x146415d8a0d85ba 0x179c2f185570a2e) (w 0x28461dc83ec941f 0x1712509c2d904c9 0x10b41fb45c5852e 0x1eda50bc0ad142b)))) (q (q (q (w 0x23fa50cc7b51212 0x54c0c34a1b82fa 0x95250ec1a9034e 0x9aa50fc2b902da) (w 0x12ac2db4a218186 0x289611985ae9447 0x289e39486f11021 0x28a61ea85470b25)) (q (w 0xa0425c8a0f12f5 0x1d6a507c1710942 0x1343404a2b92a2 0xe2c40746818a5a) (w 0x1d02516c4bb0ff2 0x11741d24a2f815a 0xe9611d87610ec6 0x245a518c4db0f65))) (q (q (w 0x105c5004a33885a 0x286251bc74b146b 0x286627a85531462 0x179c16b81711385) (w 0x28643da89ff0856 0x16fc20b874904fe 0x1ab43bb88450516 0x270e2f189510e3e)) (q (w 0x23a4420829712e1 0x23a44e349718b7e 0x270c2168971082e 0x179c16d82dd053a) (w 0x1cd450b80f292e3 0xb744b887b90dfa 0x273a4b8c5e705b6 0x105c3a589c384fe))))))) (q (q (q (q (q (q (w 0x1f1c3bc828b0b7e 0x8ec4a889710f5e 0x271e13f892e92e3 0x117411d89c3146d) (w 0x28c62a488009433 0x11743d78a190f8d 0xa2c4ed497192e2 0x285c3c2875713b7)) (q (w 0x1f243f8845d12a2 0x10924b8c9710f76 0x1ed44ff8a198856 0x5c44bd8a0f053e) (w 0x1aac356871f0502 0x1eec2f386e50e3a 0x1902507c3a50f5e 0x19c27d837f015e))) (q (q (w 0xfd41fb84810002 0x285c07985b70846 0x281c2f1823b085a 0x62f382db05ba) (w 0x4033c5b90dd1 0x8ec50f4001941e 0x203a27dc28101e7 0x1eba320c441087a)) (q (w 0x25c4000845d00ce 0x28d43ac4001874a 0x19e3de842d11d2 0x1f2c03389f90fe5) (w 0x1c1439e87710f7a 0x1f42000c0010d96 0x1d32033c7cd0a92 0x9cc13f85bf082e)))) (q (q (q (w 0x2b451a874c874b 0x5c41d2823b04b2 0x151c40043a58eca 0x41d287b08dd3) (w 0x1c162b084d0874b 0x23bc4b8c43313e1 0x129405780a70bf2 0x16dc27d82590946)) (q (w 0x1acc376823b02e2 0xe943e982810e4a 0x43d887650f7e 0xa8e15184248003) (w 0xadc1d2c17112f5 0x24d42ae8a2c8ddb 0x164a4fcc171093e 0xd6a507c52107a6))) (q (q (w 0x2640754a1f806a 0x18b430f81bf0552 0x28e6097831a945b 0x8ec15d80af04ad) (w 0x28f605689669477 0x2b451fca350d39 0x290e2098a089483 0x1d42522c333097d)) (q (w 0x21f423f4a47946a 0x27bc31480249493 0xcac1fa462984ca 0x292e05383f68657) (w 0x23bc320832b0c02 0xcae410861d0ff2 0x23bc320833507f5 0x16da1fdc8210ff2))))) (q (q (q (q (w 0x8340d14325864a 0x12843f24a4d8406 0x21c04581a8949f 0x8c01381a494a3) (w 0x295619983f894a7 0xc7252bc197005d 0x151c3e74a59844a 0xe241fc4a5b8fa2)) (q (w 0x297e2a987ce94bb 0x20ba530c2891441 0x91c2ff482f894a 0x17fe41785b70976) (w 0x221a531c34709b1 0xccc1ab4a6589ba 0x299e2a385e486af 0x2512524c4611491))) (q (q (w 0x6fc1544a69887e 0x29b627385c294d7 0x6fa537c0af04b5 0xa041d244fd89fa) (w 0x26431880ea94e3 0x8ec07982570c06 0x29d606180dc94e7 0x121227cc4f9037d)) (q (w 0x292443e844313fa 0x29de40787f908c2 0x1a6242cc8590d45 0x2c33e4a798016) (w 0x112c301867894f7 0x19e608f8a728897 0x29ce091811901a5 0x47608e809d01d5)))) (q (q (q (w 0x29f63d985490f6d 0x1ebc53fc42f1289 0x1b740004a6994d2 0x2a0e21a89449503) (w 0x2a163b28a7f0ec5 0x26c2540c0011502 0x29a400049b1887e 0x1f4c4ed874c94d3)) (q (w 0xa0413a8a690ef6 0x45428a8104fe 0x29a61c783ec8003 0x284a540c52b0b99) (w 0x14ac36a4a138482 0x21f41d983588dab 0xb7416d87f88767 0x2b411d891c950b))) (q (q (w 0x8ec15d88f4950f 0x2a260b4825891eb 0x2a12545c3590e31 0x1fe236dc2d90db6) (w 0xa9c0eb82090c82 0xaec4e642098556 0x184c33d8468939b 0x273611d89cc951b)) (q (w 0x9c547c1710349 0xe142404a918046 0xe042144a93890a 0x3942124a95884a) (w 0x34c05080bc952f 0x2a5a05ec0351196 0xee41f744318862 0x23d4079880e87df)))))) (q (q (q (q (q (w 0x9fc36e4a9784fe 0x2a6e15e88aa9533 0x2a761548169037d 0x1cb24d9c08d1365) (w 0x6fc32186150a12 0x2a7e0dd85430aa2 0x2a86009801504b5 0x19e641c86791539)) (q (w 0x166254ec27f11c5 0x8ec33c4aa3844e 0x19e630a8643057a 0xcda0aec15d09f1) (w 0x182c30844f98cb6 0x2a9615e8a708cb7 0xfda553c13d0905 0x18a404b809d0412))) (q (q (w 0x173204bc24104ca 0xafe15f82098a4e 0x149e22185250b95 0x1702554c5510bc9) (w 0x2844174aab89b6 0x5c429082590972 0x1c0411d8a97155b 0x2a5e14086c70e72)) (q (w 0x2832557c4650f91 0x2abc556ca85155a 0x1b1c39c87010476 0x2abe14088f509f6) (w 0x1e145578a610ead 0x1eea557c2d705b2 0x2ac6140823b139e 0xa0447a81430179)))) (q (q (q (w 0xa242088926817b 0x2ace3ab8927829a 0x184c3158637017a 0xb7416d87850a9e) (w 0x11ec2f389510bc6 0x1fc439c87010dee 0x287a05ec7ab0fda 0x28341e885930716)) (q (w 0xec41ac462b8bc2 0x18dc0a14a1f90fa 0x2b4465811b0c26 0x18ac2f285510f76) (w 0x11ec01a88f5143e 0x3cc36387390e02 0x10cc1fa41438502 0x19ec234880f065e))) (q (q (w 0xc6a234c6130ff2 0x295c26c4613828e 0x1b042ad87db068e 0x18ae2a182d90f02) (w 0x1edc0568a5d07ed 0x1afc37c862b141a 0xa0447a80f30e62 0xf9424e462b8bc6)) (q (w 0xc64168884f131a 0x1d4c0a6841b0512 0xb5c16c87810c56 0x1fb42f386c10e66) (w 0x1b94556462b8fd6 0x5c45288259015a 0x23d411d884301e6 0x178c2a7863784fe))))) (q (q (q (q (w 0xadc18c467b8bce 0x1ddc0a68289074a 0x2a1250fc2810e92 0x9640538a530bfe) (w 0x153c50f817114a2 0x179c4a885e305ae 0x287e11d82811086 0x294e19a85211249)) (q (w 0x28ec12c880911dd 0x29ba404c23b01e6 0x19ca52ec23b0576 0x8443774a6f809a) (w 0xc6418e82d31026 0xb5c2a187e50512 0x179c2f189091316 0x1d540a687370d8a))) (q (q (w 0x414e867b143e 0xa2452c8a1c8cf7 0x2a5c3ab8039029a 0x18743fc860b0c76) (w 0xb6c3c285490a9e 0x25442f182d705ba 0x1ce43f882810bce 0x4315867b0e02)) (q (w 0x7fc114462b869a 0xe433dc1a9034a 0x29c2ff86090c8e 0x1edc0b88259015a) (w 0x1be41a6823b09f6 0x1bbe3f582810d7e 0x234c45389590f69 0xadc38f86ad081a)))) (q (q (q (w 0xa0422c8171074a 0x24404a849a8e03 0x229c168898c943f 0x9c4044a5993fe) (w 0xe425184a5034a 0x203c05686090b6e 0x5c45298a5104b2 0xd3400087011476)) (q (w 0xa0427d823b1086 0xf941bc86de834b 0x53420d849b07be 0x151c3f38ab10eae) (w 0x69455785e50a86 0x1f920d2c4590002 0x10344698a59119e 0x69436287370fe2))) (q (q (w 0x431584590dde 0x129440441a58476 0x20d4219862b8946 0x1be43e287b7122e) (w 0xa040b887310d7e 0x1c0605687b68ddf 0x1bbe3f586ef0f4d 0x24404a84890939)) (q (w 0x249c3a44489943e 0x1b4a50fc7770c6e 0x203c50686db124e 0x5c431b8a5314a2) (w 0x8ec4218a1f1476 0x153c37b84fb0502 0x18de2f389510bc6 0x262c49389c70ea9))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc11d8001053a 0x1d5449387828da7 0x1ee236dc27f04ea 0x431b81710da6) (w 0x249421588fa8c6f 0xe941998917056e 0x53414483188da7 0x271e0b88a509317)) (q (w 0x2aa2528c33311f1 0x28ec2344a9785b6 0x2340458596955b 0x294c31585b6955f) (w 0x210c370879d02e2 0x1b4c3d7462b8476 0xcc449246d38502 0x1fe415d880f0a42))) (q (q (w 0x8ec42186e5074a 0x2ab414089c709f6 0x11ec1da86d308ce 0x2a5c27d823b1086) (w 0x1b4e1408a91138e 0x11a443e83b112c5 0x8ec421847b1476 0x1eba234c4fb0502)) (q (w 0xb742348a1f08ca 0x18ac36985e51002 0xa0454889c7152e 0x294c40744698dee) (w 0x2aa2315c0f31476 0x1b0c31587f9150a 0x119c23287350dfa 0x11a436d87b90f8e)))) (q (q (q (w 0x11a637b80010c6e 0x8dc05a83b90815 0x1e141cc82d904ca 0x104449384970936) (w 0x11640a18757029a 0x1fc43d580bd0502 0x8ec00086ef08d2 0x296205ec1a50dee)) (q (w 0x1c3c0a1c9ff08a6 0x24243b441a58d42 0x6963b58001034a 0x1da21dcc66f07ad) (w 0x10344698a59119e 0x1c3c11d81a508b2 0x2f43b780010d42 0x11a605683f8834b))) (q (q (w 0x1d043b0862b8666 0x1d7c37b8a2b124e 0xfe4053882e8c6f 0x119423387f90b6e) (w 0x1d8454b83330ec6 0x40d2875f0c6e 0x1b5c34f870d0476 0x256205ec0bd0ed6)) (q (w 0x2b43da41a582e2 0x291c0b8827504b2 0x96231bc8410efe 0xa5c3a9823b0e02) (w 0x1e0413a81710b7e 0x1dfa34fc40f1082 0x12243528143034a 0x50c52086ac8da7))))) (q (q (q (q (w 0x12240b8863704b2 0x210436988010a8e 0x210436982750476 0x1eea31bc69f081e) (w 0x1d5c1398259015a 0x5c411d8a350b7e 0x2f40008637081e 0x1da4374875a8c6f)) (q (w 0x1a8438781431082 0x18dc3b7876b081e 0x1faa05ec001017a 0x22c0d34637954a) (w 0x2734516469f810e 0x8ec15e8257128a 0x3cc34f81870c72 0x1c7234fc83902d2))) (q (q (w 0x8c50e46d39506 0x163c3088a0d0c76 0x25142e689cd0a4a 0x210c16d82d9057a) (w 0x153c2a480f30476 0x3cc369869e81e7 0xb742f189090a92 0x1d52079c2db05b2)) (q (w 0xa0413f87831442 0xb5c16c80f304e6 0x3ce05e86370bce 0x1b7413f84110ea9) (w 0x185c2108a6a8b1f 0x178455788ef0cf2 0x273411d82bd1542 0xa9454f85e48843)))) (q (q (q (w 0x149428981690842 0x95454b89cd0a1e 0x25142e682bf1542 0x5a615e823b0502) (w 0x18dc0b4829d0de5 0x1a641a2800a857f 0x10c17782ed0816 0x1e0c36d8a210186)) (q (w 0x9cc13f82750eaa 0x5a439b8459057e 0x2a743aa42bf8c6e 0x19e63dc84110843) (w 0x18dc15f81690b1d 0x3ce05e800101e6 0x16620b4c8410f01 0x9d40b442bf8a3e))) (q (q (w 0x2a643a941698dba 0x5a654d8169083a 0xafe046808b057d 0x2f4000816901e5) (w 0x5a654d876a81e7 0x5a22c7c40f1081 0x68a05ec0bd01e6 0x10a20b4c1870452)) (q (w 0x18de2f1829f075e 0x1ebc31b8a951419 0xa7e14f82b90576 0x18de3a4898b0eed) (w 0x1b9414f82811085 0x262c3ab429f8476 0xa7c1d2469f8f0a 0x12ea14fc71d0502)))))) (q (q (q (q (q (w 0x283441784b90716 0x2843d78465150a 0xae431b817104b2 0xb5c11d82b70576) (w 0x1b9438e828105b2 0xa0414f83a50d56 0x5a214fc7b90002 0x18e432384a5093e)) (q (w 0x2a4405385ff0b6e 0x8ec0b8884304b2 0x162c15c81698502 0xa041d282db05b2) (w 0x18de1f4849c8bff 0x10a369c2810dd9 0x44424e80e107d6 0xc740f782d50226))) (q (q (w 0x1d52021c14d0512 0x1b6e3c1898b1386 0xfa424e814d0841 0x1b6c15b884f08a2) (w 0x17fc36287370fe2 0x2f411d8001053e 0x263214fc2d905ae 0x14c356831b0466)) (q (w 0x5a416b85d9091a 0xb6c16c858b09f6 0x108436d87b88843 0x108616c82d70476) (w 0x1fc427d81690f75 0xb6c16c858b0842 0xb6e23285e282d3 0x234043835b0e31)))) (q (q (q (w 0x8ec36986788843 0x414f8169056e 0x20ec3bf4169817a 0x2104352877d0286) (w 0x220424482d90476 0x232c3d5429f881e 0x2b414585c309ce 0x1a7c18c813d081e)) (q (w 0x1e143dd828b05ae 0x2aca2ffc29f05b2 0x139c37b892904fe 0xadc207828b0b86) (w 0x5a414f87850bfe 0xb6405e823b0002 0xc640a6875482d3 0x5a214fc2730502))) (q (q (w 0xa7c1d245ff9532 0x5a415e82d70bfe 0x1584269429f8002 0x1a7e53887548cf3) (w 0x226a369c23b1539 0x53407046db88ca 0x17fc021869e8ddb 0xb5c2448a710f06)) (q (w 0x171c14f82bd05b2 0x2f4000829d02d2 0xa7e005802c8087 0x10c54c84110d3d) (w 0x10e0b482bd0002 0x5a6050823f04ad 0x17fe0c9828f0369 0x1a7e132820b04cd))))) (q (q (q (q (w 0xec4377c1270ff1 0x1c0610588908de7 0x147c2c9834f096d 0x1bca1a7c549093e) (w 0xc841a046f3901e 0x198c25b83b111a7 0x127c28f8aaf0c0a 0xa42f28701024e)) (q (w 0x15242f183b1069e 0x181601486f2869f 0x127c2a4834f0989 0x129411e85b6869f) (w 0x1c061608a808de7 0x1ac2402c16b1009 0xcda358c7270016 0xbdc156492986fe))) (q (q (w 0x262e2da825492c7 0x5640de49cd8972 0xfac1b34205840a 0x28ae2738368943f) (w 0x35a516c173120d 0x6c00c8145017e 0xcd419688069483 0xd941f78368900f)) (q (w 0xfbe00f801900ae 0x1a12523c52f0a0d 0x10743764a53869e 0x29ae27086b894b3) (w 0x19f2540c4170b89 0x2a5614a8a83923a 0x29d254cca530019 0x20a53ac01b0032)))) (q (q (q (w 0x17bc23b847505e6 0x2a86450800c953f 0x17e2436c17110d9 0x6e2556c4a3094a) (w 0x4cc1584ab1846a 0x5c425c41338272 0x6400e8ab08563 0x2ace0a6831c9563)) (q (w 0xfd255ac171120d 0x2992257c5b7095e 0xfcc12c4a658ac2 0x2ae64928171156f) (w 0x16dc55dc4b307f1 0x2afe25785ca957b 0x14224c3c2f5130d 0x181444a41cb8396))) (q (q (w 0x17942f1868505be 0x2400785430ac2 0x27bc2f246058d2e 0x2b0e3fc8ac185be) (w 0x1732562c019124d 0x15fc0414ac7857a 0x88e11682229593 0x2b2e2a784610bc5)) (q (w 0x640a6841b01b1 0x153c2f44acd8036 0x2b3e21583f68bd3 0x27aa568c28311c5) (w 0x90441d49eb85ba 0x2b5611c883a95a7 0x242be86850d4a 0x2b5e04185790d7a))))))) (q (q (q (q (q (q (w 0x1a1256cc2cb0559 0x1af411c80091076 0x1a9456b857f0af6 0xbd423985f08d7b) (w 0x1af64c386bc95af 0x1af454f4adb8bda 0xc8c1b946bd95b6 0x1a7452c86c4953f)) (q (w 0x64139827704f2 0x643764adb8036 0x111c2e546ed8036 0x2b7e004860e95bb) (w 0x2a0a570c2970dd9 0x2b424f86b910ce 0x2b7c0048ae10d12 0x9042078adb0b6e))) (q (q (w 0x243364a838d4e 0x2b8e50b860e95b7 0x2a0c35a8adb147e 0x16da541c0090d4a) (w 0x27bc05b87f9105e 0x17944398265024a 0x1a5c348800f12a2 0x1b3413e82d90482)) (q (w 0x25a56dc0090d32 0x3c4f585e510e6 0x25e16c86970d22 0xccc48b838d097d) (w 0x2b3425186a91012 0x98c05a817b0b6e 0x1a44007817104ca 0x1ad416c82410d2e)))) (q (q (q (w 0x1a6413c8adf012e 0x2456d869d0d9a 0xa4c4a780d69013 0x1ad40a688090d42) (w 0x9e434e8adf012e 0xb64541869915b6 0x6400486a70482 0x1a9435e86cd0036)) (q (w 0x1a6609880ee812f 0x2d413282d7055e 0x1a9413c823900aa 0x2792404c0970596) (w 0x6c40bc826305ae 0x1a9402a8019003a 0x27924a7c0970596 0x35c0a2894f0616))) (q (q (w 0x15400d80191012 0xb2c35282790472 0x1ab200dc293012e 0x193a404c42b11d2) (w 0xe244a7c2c50c06 0x3c47483f90206 0x7844f2c0ad0d2e 0x8e405688e304b2)) (q (w 0x38c1574a8384f2 0x11742f3842505ae 0xa74541860e81c7 0x1b2400d86890012) (w 0x6e35280970012 0x16ac26f895f0d09 0x14a428a868d0c0a 0x172c38082c30a1e))))) (q (q (q (q (w 0x181611c80090b9e 0x1812541c0091541 0x1b343528a83046a 0xda2302c01b0d7a) (w 0x7c00c83eb081a 0x2427586eb1507 0x2b3600486ea9543 0x294a56dc2930dd9)) (q (w 0x640048365068e 0x13945294ae5803e 0x34566840d15ca 0x992529c0091542) (w 0x82205cc2e10172 0x18ac30742098582 0x2456d86891543 0x1a72566ca530d52))) (q (q (w 0x1ab43158adb8822 0x6c5668a530d52 0x1bac30286bd0d9a 0x6e004801b0c0a) (w 0x242e48ab90c1d 0x9e40b8823904aa 0x172c2578ade8c0b 0x26407446eb8472)) (q (w 0x181630286ea94a7 0x2494375c3890b95 0x4942f34acd8a52 0x183a56fc2e104ca) (w 0x5c412c8009015a 0x2449d86c895cb 0x17e4053860e9277 0x24ec15884a50946)))) (q (q (q (w 0x8e4348800f04b2 0x1a46004817104f2 0x141c1bc83bf09b1 0x15e02b852f0ac2) (w 0x166443e835307ad 0x2423d8057001a 0xe4056833680af 0x113a1ebc6570c0e)) (q (w 0x504243848508ba 0xf5c4d4833306a6 0x1a3456f80570d6a 0x28b40bc84a30d72) (w 0x68c1588925126a 0x12c0ee81e50352 0x96412a80ff058a 0x1b240b882790472))) (q (q (w 0x19bc32686330012 0x1b2416586910cea 0x15e14e80090c0a 0x19f21ebc5571041) (w 0x1b34004801b00ae 0x6e04b86a50d7a 0x1a8414a84e91561 0x15e1a786c1106e)) (q (w 0x10fc35a840f0b85 0x2ac4006851f0b96 0x113e004829509c6 0x1ae422788370cf9) (w 0x1b1435e86cd00ae 0x15e35280090036 0x341f7834f14d5 0x2420f8ae114da)))))) (q (q (q (q (q (w 0x107457043ef852e 0x245c21f86b5089f 0x15c34e83ef0d52 0x6c36286bd0d9a) (w 0x1aa202bc0090c1e 0x28fc20986ad147a 0xfbe16585d90856 0x1ab40568a950b7d)) (q (w 0x1a2413b82390012 0x1b1435283ef146a 0x2402b86c90036 0x4f424b401b812e) (w 0x21cc5464057819e 0x138c2e040978bce 0xfbe2518600819f 0x1312302c57d1591))) (q (q (w 0x10d41fb46338762 0x1a4621a85ce8ceb 0xc52122c2450b6d 0x672352c289029a) (w 0x30c44746b9843e 0x179a360c2890d7b 0x1bb249dc1190236 0x2b1400d46ed8836)) (q (w 0x28fc1418688947f 0x288400d4a3f8012 0x179c22e866c94d7 0x2416b82f10d9a) (w 0x9cc5358a958036 0x28fc35a82830d3a 0x7427185fe947f 0xfe22ffc01b0032)))) (q (q (q (w 0xccc41a8a6b84a6 0x1a1424f84ed0d52 0x1a722ffc0090bfe 0x16f2562c27f0186) (w 0x28fc36282730bfe 0x2b24562867c9593 0x24139801b04d6 0x1a742278000958b)) (q (w 0x16f42ff867d04fe 0x1a9c2ef800904e6 0x28fc362801b05ca 0xf1c041444f958a) (w 0x63c2f885ef0bff 0x6c13982f104d2 0x2430286b88d8b 0x9a452086c50bde))) (q (q (w 0x181600d827305e2 0x1a8436281370be1 0x9ac302868904fe 0x6c22786cd05e2) (w 0x1ad2227c00904e6 0x113c3074605952a 0xf8c2d4444f8012 0xca425184ba8d43)) (q (w 0xf2c11285ac8d73 0x24742da88348d8b 0x21c412b4a3f82e2 0x290621a83f490e3) (w 0xfe435a80ad15b5 0x1b342f3866d08ba 0x2400d82d705e2 0x2a5635486ad0666))))) (q (q (q (q (w 0x30c562c62b0d11 0x2400d8a9504d6 0x21ba54ac6a90d5a 0x29d45624ac985e2) (w 0x1ab4004801b152a 0x181451046a98d52 0x87c2ff46058036 0xbc446282690bde)) (q (w 0x1bb430245ff8036 0x84c18e46058d52 0x11ac1b080830916 0x6413582690812) (w 0x1164489801b003e 0xf7c4048492803f 0x20e00d82ed0106 0x1ab40568acf00ad))) (q (q (w 0x7c041826b016a 0x1a24354844f0036 0x7e354840d0012 0x6b435383a50cf9) (w 0xc6418e82b70596 0x7c177814704d2 0x113c30280090036 0x17fc09b826a80af)) (q (w 0x6c041c2f1118a 0xbbc062826a8bff 0x6b447846ad8036 0x6b611d800111c6) (w 0x183a376c2cb0631 0x9a437686a7035a 0x17fc00486890036 0x1a1202ac055029e)))) (q (q (q (w 0x13ac272800d109a 0xb5c17286a70002 0x181402b86ad00aa 0x24354844f0036) (w 0x1a1202ac5ff0d9a 0x4a418c40579122 0x1a4c1658131003e 0x181400d82e5111e)) (q (w 0x3200fc5ff0d9a 0x2ac40c9817900ae 0x64004801d036a 0x2b9433e40198036) (w 0x7c353823b0032 0x1b3402a86050d12 0x113c00486c90bfe 0x7e54186b4803b))) (q (q (w 0x15600e844f0db9 0x8a410182010bc9 0x27d40d186150c96 0x3c0b88acd0e02) (w 0x5e400f80578d2e 0x15433b82e504d2 0x1aa4227801b0012 0x16ba00fc58b003a)) (q (w 0x87c10986b507d6 0x9a40bc819d00ae 0xac433b850f05ca 0x1374342849f0dba) (w 0x113c00d858b003e 0x2433e801d0d52 0x197455c8336803f 0x249402685b50946)))))))) (q (q (q (q (q (q (q (w 0x40c3808acd0562 0x1a5c00788a10b9a 0x147c354834d089e 0x19f400f800d003a) (w 0x139454c400f8012 0x24007801909d6 0x1b32007c01d0d52 0x3e00d800f0106)) (q (w 0xfdc0f285c913c9 0x9742da823b0972 0xa1c33e817104b2 0x113c00d8009015a) (w 0x167424c4019801e 0x2400c860e803b 0x662bb81ca8013 0x3c00482890d39))) (q (q (w 0x13a42e140098036 0x6e0568a3e801f 0x9ba00fc4191411 0x8f412c4055850e) (w 0xb944c9405782d6 0xcb44024083850e 0x5640c24131866a 0x50a0cec2ab02b3)) (q (w 0x1b8c34241438012 0x13620d6c5430a92 0xea437741cb8ae6 0x113e13c893c8407) (w 0x6b22ffc10f029d 0x2440a41ad8012 0x14d600485348c0b 0x17a33ec0091025)))) (q (q (q (w 0x24427405f8012 0x1a7600488968d2f 0xf3229fc0090a7d 0x244c643cd8012) (w 0x1aa6004880c8d4f 0xc2356c0090dc5 0x2401740318012 0x1ee004807a805f)) (q (w 0x1da016c0090059 0x2403c40778012 0x1ad6004899480f3 0x295a366c00913fd) (w 0x2445346e38012 0x26004829e8ddb 0xa7e385800b0d11 0x200413185431165))) (q (q (w 0x12c44c5468985b2 0x91412186008ddf 0x20161f5849c848b 0x1b42404c2350b65) (w 0x260a406c7130016 0xbd42f848138afe 0x213e29488fc902b 0x17642ea82cf0d39)) (q (w 0x1a7416685d6912f 0x229e44b84530d4e 0x11fc08f820f1005 0xccc21285e71492) (w 0x11744d783f5066a 0x91e12385b69007 0x13741f583f106bd 0x135c10985ac9167))))) (q (q (q (q (w 0x11ac1e448e38ada 0x4ac20548f18ad6 0x23c4406846f092a 0xce41c8839f11c6) (w 0xd1c206835f1166 0x17a1c8c3eb09ba 0x16da1cfc3a10226 0x80455448b38962)) (q (w 0x23c628884fe91c7 0x96247ec2350b55 0x2a2249ec4bb0b6a 0x2504389498d847a) (w 0xb524a0c2390476 0x23b24cac31d05d6 0x252a476c0930122 0x254049850f0a2a))) (q (q (w 0x279621a85ca9297 0x12e24ffca6f07b1 0x25fc12e4a098a2a 0x14a42e5497f8586) (w 0x2396472873e94af 0x1c2c38f862b0e35 0x12262448411081a 0x29be1d483b50b25)) (q (w 0x179253ac2871325 0x382541c55105be 0x244047804f0166 0x111c19783f49513) (w 0x2a6622485ce952b 0x6e40db815f02e9 0x2ac629188ee9553 0x147c39984db12b9)))) (q (q (q (w 0x143c27388ea9573 0x152439985af0b62 0x127c04a80930a86 0x2444ab831c812b) (w 0x8e44e748eb8126 0x1c4c38789578e16 0x9cc1458295052e 0x1c4a04ac09511d6)) (q (w 0x9cc145829712ae 0xb2c05e871691d7 0x24c04888eb063e 0x1cac433870f0bbe) (w 0x23ac2de4957812a 0x219c387895709b6 0x1fea475c0950e56 0x1cac475873b1572))) (q (q (w 0x1c7c2448727012a 0x210451a80c6812b 0x23ee02988fa91d7 0x35a4abc49f096d) (w 0xadc04f831512ea 0x244047844f04b2 0x1c4a4bac2390126 0x273e4a0823914c2)) (q (w 0xa2406180b301ad 0x2ae6048808f009e 0x2d418a89c901ad 0x5e4131826705ae) (w 0x59c0b8870f0362 0x24c048808f12ea 0x25439b8279139e 0x1a7c43f87f884cf)))))) (q (q (q (q (q (w 0x189c31a80250282 0x2bc05385b7105e 0xa4c387817104b2 0x1c4c13c89ed04ce) (w 0x1b3c04286951572 0x25439b84890e4e 0x5064e7871f0192 0x24414382e50629)) (q (w 0x24bc38f42678126 0xb2c02985d88c6b 0x2e454187f892eb 0x99c18d87131282) (w 0x173422182b7101e 0x21434a851f1142 0x27d436780930122 0x1c9c141873b0e02))) (q (q (w 0x250604a87370912 0x272611c80b91585 0x110c133880f0e26 0x1a542e685cb056e) (w 0x27d414186cf010a 0x27224e7c4890e4e 0x272614186cf010a 0x15742f2820b132d)) (q (w 0x132c0b581828abb 0x29cc1a983510976 0x118c24285e707b2 0x1bbc2ae87f9027e) (w 0x99c4c982b70e56 0x2724389828705ca 0x185440786730c7a 0x25044e78529009a)))) (q (q (q (w 0x68436780850d2a 0x25d439d870113ea 0x1c9c0a0870b0506 0x99e04a87370912) (w 0x5e41d980cb0365 0x221c18a84d30e36 0xb8c4ae85cd056e 0x1854399865309be)) (q (w 0x110c39585430a9e 0x292444d85e305ae 0x1b4230887310fe 0x27d4380826700d6) (w 0x1a5438b89750e76 0x1c9c0498091010a 0x1b60a0870b0912 0x153c46d84df0e65))) (q (q (w 0x25442f1872b0e26 0x24c04784611136 0x1ff2065c4890e4e 0x1ae40a88a970142) (w 0x5d438d873304b2 0x240427284df02ce 0x14434a828711b6 0x1b3c049808f010a)) (q (w 0x8ec0a0870b0506 0x1cdc03680cb13d6 0x5462448727012a 0x18b431d811d0339) (w 0x11744f787f90c3a 0x25444008265136e 0x1cac0a8871305b2 0x8ec0d086cf010a))))) (q (q (q (q (w 0x1c2c14188f513d6 0x1cdc03680cb0282 0x257c2448727012a 0x1212036c06d0476) (w 0x27e41ec813f08c6 0xc8435c84c50ab6 0x13411f85f90ce6 0xd3c37985b711de)) (q (w 0x21434a89f50e02 0x1c2c24487270d9e 0x211c1c5849f0282 0x1b4387893502e2) (w 0x4fe16585dc8197 0x143c065873b00a6 0x438b870f126a 0x32e24485df00da))) (q (q (w 0x1c3c2da88fb0561 0x1b400087170596 0xa0c31a84890bbe 0x1c3c0b881410e16) (w 0x54604a873700da 0x9642db80a107dd 0x184437981710d9e 0x27d4036870f159a)) (q (w 0xa0c0a8873b0e02 0x122439381410e16 0x1a5404280950e6e 0x1ccc4be871a812b) (w 0xac4300851f0d72 0x184404a85b5047e 0x27d43808acd0de6 0x21434a81510e76)))) (q (q (q (w 0x5c424487270d9e 0x32c395806d0e1e 0x21617888d480db 0xf5404ac5110b25) (w 0x12940a984b88197 0x1d450a87228283 0x1c7c056807300e2 0x23b2038c4890e4e)) (q (w 0x17ba039c717056e 0x252c399407585d6 0x546036873f0a3e 0x14c2ea850f1221) (w 0x1cfc48c872f0942 0x29c4e9415380da 0x295425284a3006e 0x1b3c34a88df124a))) (q (q (w 0xf541ad833300e2 0x143c19984890e4e 0x54c39980530baa 0x5c44e641538e3e) (w 0x676036873f11ce 0x3820d9c06d11c9 0x1c2c048808f082a 0x8e4438408f80e2)) (q (w 0x9a2133c09f0e26 0x6cc13343218316 0x1cfc4738053011e 0x1c4385829300da) (w 0x143c15b819c811f 0x1c3c02985d50bb2 0x1cdc0a9871b011e 0x1b7403985cc80a7))))))) (q (q (q (q (q (q (w 0x1ce0a8806d0e7e 0x1440278995063d 0x1c3a027c0930122 0x1c2c027829300e6) (w 0x1cfc473873b00e2 0x13e39b805300da 0x146038870b082e 0x1c438582971511)) (q (w 0x226a027c04f00a2 0x10bc23f405188c2 0xb644db405388ba 0x1c6005802e80db) (w 0x1ab2039c04f103d 0x1a12047c04f0016 0x572048c04f0016 0xc8c494409383b2))) (q (q (w 0x54e046820282a3 0x289a0aec4a111e1 0x2244aa419d8d6e 0x7662ef80008367) (w 0x3ca098c0150261 0x68402140f38bbe 0x80e2da82448087 0x9162c080810b05)) (q (w 0x2f2133c5191459 0x68407940bd8bbe 0xece120868881e7 0x9c21f7c9b10b95) (w 0x20340178489805a 0x160602784770016 0x87c038c04f00e1 0x18d601e81b68b07)))) (q (q (q (w 0x209a342c03d0371 0xe5c19c4689826a 0x1b2219cc36506ce 0x126a1b2c04f0016) (w 0x15ec2f74695829a 0x11d42bc85ec8d93 0x1b3e2bd89828af3 0x160a364c2fd0d91)) (q (w 0x10d43df4137826e 0x22385c9b10f62 0x5c43ae4009809e 0xfc1f88a2a8e1f) (w 0x29b42498297052a 0x1c4e02783eb0832 0x108c10783af11b9 0x5da38bc5e70bc6))) (q (q (w 0x1ca111c15f0446 0x63c46a471b8786 0x52c1e685ae8e3f 0x164a393c04f0916) (w 0xedc534472b8796 0x1a9c34b85da8e5f 0x16ac2d4823307d2 0x8cc18f4733809e)) (q (w 0x1cee27585b28e6f 0x109c211812114a5 0x109e30b88ee8243 0x200a31ac4eb0c69) (w 0x1cfe4d7842d0a92 0xde23fec4e5107d 0xa5400743bf877e 0x200e0b884ba801f))))) (q (q (q (q (w 0x134a0edc13903b5 0x13c13684d50d12 0x20360278a7a8d13 0x207e02785350a11) (w 0x8da41fc0c70815 0x211e24b849b0732 0x3ba438c04f14f1 0x7cc0ba487f820e)) (q (w 0x23962508a0891b7 0x5cc41981e504a9 0x1816027860491cf 0x19f229ac04f0a69) (w 0x13c02f467d809e 0x209e027882680bf 0xfa020c04f0081 0x13c34b403f809e))) (q (q (w 0x1a76027869c8d2f 0xf3229fc04f0a7d 0x13c35343cd809e 0x2e027800a8d4f) (w 0x1b3235ac04f0d69 0x13c37646cd809e 0x50e02781428ddb 0x229a44bc04f112d)) (q (w 0x13c1cf48a7809e 0x179443988dc809f 0xb24163805e873f 0x23762bf85ee858f) (w 0x4e423882f30015 0x2a476c5ed0bde 0x153c16d41c98392 0x227e166889e85b7)))) (q (q (q (w 0x17ba136c19304d9 0x137c40448f185ea 0x2406144888e91f7 0xaba1ebc55907ad) (w 0x7c402f89118212 0x7ac15649198742 0x246418d810f00be 0x84c0fe41eb8742)) (q (w 0x1ecc04187609233 0x37a494c78b0eee 0x7b40fe49418dee 0x252e142895a83db) (w 0xa16142803501a1 0x224aac5690be5 0xc24adc5770aea 0x8542d7495d8016))) (q (q (w 0x1a263448a7492eb 0x9b24bec2e5055d 0xbb44ae426d850e 0x9c24aec34905de) (w 0x9ba4c1c0c505de 0x63c1374993817e 0x30c144826e932b 0x1224204899a84df)) (q (w 0x1c20ccc19904e2 0x39a244c47708ea 0x182401b40e581ca 0x1826060800881cf) (w 0x6da461c3eb1185 0xc724d8c23509be 0x273611689c985da 0x12724e7c51f0971)))))) (q (q (q (q (q (w 0x1a3a1cbc397073a 0x11bc235839d8016 0x1f7c21a87c08d1f 0x206611c881893a7) (w 0x12ea4fcc1a50ec1 0x2ad43b54a098942 0x247c3b74a278fc6 0x200c3b84a2b8fbe)) (q (w 0x1514253892c9007 0x1ed425387b2945b 0x131e25384c694a7 0x37406f810b0165) (w 0x42e11d88a481bb 0x1c0c3f385110fd9 0x29a60e38164914b 0x29b63f488f90fdd))) (q (q (w 0x2ad253cc7030b99 0x9e43c34a7b8a2a 0x1fcc079876c9513 0x2041804ab58f2e) (w 0x25d611089749573 0x1ef255cc07f1571 0x1e6a561c78b017a 0x4d40044ac58002)) (q (w 0x1f6c2a987e295b7 0x15242a387d895c3 0x8bc2d74ae195c2 0x2b9e16c877695cb) (w 0x1df2574c34f0f01 0x1e52575c79112a2 0x2bac2a4878112a2 0x9e4141874295d7)))) (q (q (q (w 0x23c4cd86ac95db 0xfe408083f48d5b 0x41608381049337 0xaa41538207037d) (w 0x165c0ef8592820f 0xb40178054837f 0x1564848794805f 0x1e4a0efcaeb0bc5)) (q (w 0x2f43ca42a7817a 0x21ac02a87928553 0x21ae534800a80ab 0x1dba534c55d1021) (w 0x6943ad4aeb82e2 0x2bc60ca800a95df 0x2b920d6c1ad0bc5 0x2b842f14ae58ae2))) (q (q (w 0x1d9c2a9876895e7 0x254e4a9876895eb 0x2bde1dd83c70b5d 0x136257cc1710ec1) (w 0x28a257dc2190436 0x14543c94a298a22 0x2bfe25087e695fb 0x1da2580c22f0635)) (q (w 0x1dda581c707124a 0x161a582c77b087e 0xb42054b07878e 0x53414d402d8062) (w 0xc6a584c31b062e 0xf543ce4b0b891e 0x8e44974b0d8f62 0xb9c5804b0f84ea))))) (q (q (q (q (w 0x2c4620886949603 0x16ba589c2710da1 0x2b842f24b158ade 0x46e08d80d2962f) (w 0x2c6615e823b0549 0x1dda08dc1250235 0x9e43ba412584f2 0x1e442a987929637)) (q (w 0xfac2068492963b 0x230e0a688c2963f 0x295a590c3ad153d 0xb0c54c4a578886) (w 0x2c8e14089c69533 0x2c9601480270995 0x1bae29486eb12ad 0x121a593c38d096d))) (q (q (w 0x82c0d14b2987b2 0x293652685e50402 0x1e3a595c66f07b1 0xe9c2624b2d8002) (w 0x1fe41ec890e874f 0x243e026880f0ce6 0xa4c597c14d063d 0x2cce38088ee9663)) (q (w 0x16dc59ac24f07f1 0x2ce611d878e966f 0x70a017c321005d 0x1c9a0e1c3cd0ace) (w 0x28e2393c22f0ace 0x52434e4a398272 0x1eea59dc5db063e 0x59259ec7b7069e)))) (w 0x9e44794b3f839a 0x2d061a787d091e7 0x17345a1c24b0b6d 0x168b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010489403),(3,14794586003383372529668),(4,113261375897751),(5,113261375938718),(6,16107454576),(7,136905372663977),(12,1062978720179380399),(13,382846104259338265),(14,72846599242925462586622112),(15,136904701649097),(16,1327111),(18,1252017190694215698),(21,1327241),(22,14899937442),(23,104465954169001),(24,1630370),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,11275534473),(32,13423018121),(33,9372062951975256809513),(38,15089778950057228369924),(39,130306960498860),(40,69825901371471),(41,572025878663094352),(42,8855491099960185708638),(43,3758383124),(47,13691617436),(51,8855473106448706035808),(54,571989592027619366),(55,14942214005766452543494),(56,113261375971486),(57,113262516822174),(58,17114710203),(59,1327263),(60,1433762),(61,1695906),(65,127006143865001),(66,140200014848166),(71,1071983718733037726),(72,1035941175671111782),(73,1342132618984276011),(74,62129789821008),(75,314465787518850522659967598598),(82,140204713124081),(84,562980743102570521),(88,10182981046451145187346),(89,1278101),(92,4685725226541284319257),(93,12282224793),(94,131952670662715),(99,100066162573463),(101,508967238213836873),(102,12550742100),(103,1121523315305283753),(110,972878684850667656),(113,6936818014670608367707),(114,15121510078609214046209153087049875460),(115,215506963595273),(121,131949918642217),(130,104465953955995),(131,737844302162181460226912567322),(133,68723637968922),(141,427872753006354440),(142,1270064574820999191),(144,85232664893609171287769109),(146,100063678988345),(148,123156108107928),(152,25692219484141622464217094),(153,1004406083547381919),(155,1076482920313839767),(159,139104060407995),(160,7248076835),(161,16980467937),(167,1008894837821505688),(168,1459212463790161989),(169,14462675240287337824262),(172,10847144907794861588519),(174,62129789821002),(176,1400997),(180,32989107134483),(186,11544076450),(187,11544101029),(193,10846928735012546469922),(194,10847144907794660253730),(195,10847144912193109418018),(204,8781690633207967834287),(205,819750800968704162),(206,569483248557709473859642834972),(207,1035927981531652258),(210,7584178217),(214,89068965601374),(217,23575750731575332442406918),(223,62129789599789),(225,8892389100502855819420),(228,1058459173606678686),(229,1148547113099509926),(233,1342104578082299938),(236,123156577640507),(237,122608164495519),(239,8855473085561676226654),(241,21104030009141027007055575222650454020),(245,1067474620473901243),(246,1080961229026295973),(254,1080961229026328744),(257,14647012062340782800900),(258,1342104577746755623),(260,8389533741),(273,71938096818042949724315811),(275,1369121227842879528),(276,1369155862660497452),(277,1369155862660481064),(283,1080978823360118984),(290,1144046262788374758),(291,6577152035),(307,876589),(310,127005875314838),(311,104465886920857),(317,819747501359702073),(322,4464440851152175808532),(335,927837191354384408),(337,3468402267055121195059),(339,8855491099959246184554),(340,1080966176425631856),(344,7248560169),(351,8389533713),(355,13691756731),(365,69826572410959),(383,17114259615),(400,855785096552456355),(402,4631060530),(405,132043682994921191422822028168034093416452),(411,11953868503918762827842),(412,1044953874296258696),(416,1468216364308684866),(417,1468229558850871362),(421,126457663258823),(423,69827377897575),(427,46734143701000),(431,8560329705424172949700),(434,1135020367473262716),(456,8892371098750474960950),(459,1013428677173092512),(462,1144027566728003710),(463,2576143350272859703850055873200134),(466,32989308715049),(467,495452590436917327),(473,8523287544602980450359),(476,14315105791298295660616),(478,1085497268139319472),(479,13691871431),(486,132507057873052),(491,117572721930475793989894150),(492,12396716465226540220488),(493,12396716473473078771788),(502,1008921229322191048),(503,8389492833),(504,1810629),(509,132043682994921191422674445203847115751428),(528,13422329873),(531,11031495253841127014404),(536,436900847008833565),(549,1947341606001797778061369811271684),(551,66524480462884),(564,5704810521),(574,65289410679062857581273236),(580,140202699243687),(584,72846488539943021856555169),(599,59929558425650),(606,17114734799),(611,60480321019942),(612,17114710199),(636,14647093138680357363778),(637,66524413272105),(638,90069069184355891866329122),(642,60480320782378),(659,68727060832333),(666,139104127639708),(670,131957302050973),(671,1067481769648562348),(686,8523669551),(700,17114685647),(704,9408843893571224715318),(705,131405465313438),(711,16711950519),(717,140203907309743),(738,136904768684185),(756,572019281593229374),(762,140203907596463),(764,14351864145614343290884),(765,8781690632659420176586),(766,14499438098204019703812),(767,1008927823371681944),(768,14647012050793696116740),(769,14794631044877875544068),(770,1139541013624758459),(772,113261375856791),(773,3252489),(774,508967238280912973),(775,1327188),(776,14610163604140780027908),(777,1013414382380908703),(778,14942204997467551956996),(779,3186987),(780,130857387548838),(781,752135226389880882),(782,14610172612439680614406),(783,3219755),(784,3219787),(785,7010609525906390458528),(788,151098332143503642042877495923767377002502),(789,5704851481),(790,3219739),(793,495452590437032015),(794,72845197051658138817970329),(795,8892344074404938490016),(797,3252519),(799,3219805),(800,118780540864369113610452996),(808,193137688850243785514731831302),(810,1327109),(812,12483739699),(813,9777116656828877504516),(816,3252551),(818,3187019),(819,3318091),(821,1327121),(822,1327194),(826,68725584338964),(827,12483575866),(828,1085496718383702182),(829,91882494613610099357548552),(830,1071985916615409820),(832,2515296122368746694291070814126084),(834,70125113957525223174865049),(836,8560329682882506596518),(837,13423099976),(838,15704801386),(839,1144038015376932990),(840,68725584339004),(841,139100771770522),(842,1013431976446263449),(843,16980213949),(844,10470252695),(846,139104396091548),(847,252231819058339862),(848,8892402629997261234383),(850,8301890620464873996441),(851,139103322218668),(852,139104395690145),(854,1071983718733234334),(856,1008919577906888800),(858,1071985916682657955),(860,4899495972),(862,102816686727321),(864,12550856857),(866,8892402629997260054577),(868,140203504623791),(870,16980467932),(871,17114685615),(872,12215140406),(873,382838957635084313),(874,68726389317673),(876,130857655943341),(877,69825901322319),(878,68723436617769),(879,9298240007917838893258),(881,15503646887),(883,1085495068512084144),(884,572019282264154167),(885,8389451853),(886,139103993036956),(887,59930027982904),(889,35),(891,13423149193),(893,8634112177563251892320),(895,1144037465621381295),(896,1024045),(897,131957099831405),(898,1085496718383702214),(899,7248633924),(901,15033409629),(903,102265856147493),(905,1121528813467713737),(907,21103766325435267874738477549570097158),(909,1004412131129745566),(911,104465886994601),(913,113261375897690),(915,8892389113150460780705),(917,114906549305452),(919,123159329726664),(921,9335137999664952705249),(923,1085470876638748832),(925,8892393607402762928297),(927,38387195238942857802940422),(1019,1044962120431902883),(1020,14462598659850004201478),(1021,68726725288021),(1022,127007083274406),(1023,123158724870213),(1024,69826370822199),(1025,1144006672785358916),(1026,8892344074404938457248),(1027,1724175665335251888982071854546948),(1028,1085497268139327657),(1029,8892344075504718553248),(1030,927837192025522216),(1031,14499483139698522718212),(1032,1582216129875072045039775274549252),(1033,17114652847),(1034,17114579103),(1035,6577152055),(1036,463904850238169129),(1037,9999974485),(1038,1008889885857849365),(1039,1139541563380416668),(1040,14351918195407746891782),(1041,16980222155),(1042,4169450608248899780682),(1043,131404995747998),(1044,846777896827855001),(1045,62129789820970),(1046,1071985917487964323),(1047,1769969080590188548),(1048,139104396075196),(1049,7248601124),(1050,53881774612516),(1051,46732935503897),(1052,68723436617764),(1053,7181492274),(1054,30789547139077),(1055,8191327255110419202200),(1056,16711876791),(1057,3758505989),(1058,16712007863),(1059,72543851211628798138712224),(1060,1884165),(1061,68725987041340),(1062,69826572509246),(1063,68726054035529),(1064,9187564043772244574344),(1065,1085470876638716064),(1066,69825498669118),(1067,30790016860180),(1068,12214804485),(1069,16712007881),(1070,14966317118),(1071,696325),(1072,5),(1073,16712007905),(1074,16712081577),(1075,16711999657),(1076,1085471976150343840),(1077,7600900822769125843102),(1078,68727060881449),(1079,17114603710),(1080,1117005968963780728),(1081,8523472958),(1082,1040453574210429078),(1083,16712081609),(1084,15436529748),(1085,14966317166),(1086,8523489359),(1087,12684869787),(1088,136905372786904),(1089,59380540809289),(1090,69825901084719),(1091,130857454854345),(1092,140203236507855),(1093,17114652879),(1094,1071984270166646953),(1095,102816686727318),(1096,69826572509222),(1097,6912786470),(1098,7382818886),(1099,139104395952315),(1100,9335137996364538552496),(1101,69825901346895),(1102,69826572509278),(1103,1139539911093215405),(1104,8389533788),(1105,508960090515644448),(1106,138554573144173),(1107,139104395993275),(1108,1067476271016558792),(1109,8389533756),(1110,130857454854183),(1111,128651249950725),(1112,1040432681274597526),(1113,7315275813),(1114,16040058974),(1115,132506722296015),(1116,8302007703607811686536),(1117,16040058942),(1118,828762948092846230),(1119,1085497268139327663),(1120,1085471976418902185),(1121,1085491220154228889),(1122,17114579127),(1123,9408924972659309617328),(1124,103365905473687),(1125,328785314934104084),(1126,16980344989),(1127,876594),(1128,136903761068104),(1129,1468216364308684869),(1130,104465886945446),(1131,1085495069048692899),(1132,70126220762173494508462216),(1133,12684927138),(1134,140203236245679),(1135,59380205264969),(1136,68727060914268),(1137,69826572066863),(1138,8389484580),(1139,56628607336493),(1140,6174711833),(1141,136903694467223),(1142,140203706294435),(1143,14315015698961427202052),(1144,17114710175),(1145,66524614680598),(1146,32439351353369),(1147,8389484604),(1148,7584178244),(1149,1085497268072218793),(1150,1085498367919587497),(1151,69826169856038),(1152,102816619372694),(1153,1144042956669296749),(1154,508967238280945737),(1155,7248633892),(1156,69826572542046),(1157,1044962120432017571),(1158,1071983718196240547),(1159,10231593175417580639521330650794281237140205518852),(1160,995399983871516829),(1161,12818833502),(1162,103907607330852),(1163,6174711881),(1164,1080961228892078247),(1165,15905603620),(1166,30789681356820),(1167,6912770089),(1168,32989107265556),(1169,802871),(1170,7248314409),(1171,123707340300424),(1172,459413345372913704),(1173,508960090515800137),(1174,495452590436704297),(1175,382836758007808025),(1176,136902688047273),(1177,1053965466496483421),(1178,7248601129),(1179,17114316911),(1180,17114710079),(1181,8523096095),(1182,37387153735700),(1183,136904768684215),(1184,65289373785574160406356118),(1185,101166882226239),(1186,8389361723),(1187,8892267489015909703772),(1188,15905824860),(1189,4464440851153048338457),(1190,14832083004),(1191,307032101584110996091390001156),(1192,69825297080375),(1193,8633832901059369746472),(1194,1148550411634589886),(1195,7248601156),(1196,7584178212),(1197,1076489519061254295),(1198,127006949236919),(1199,843826),(1200,140203907670238),(1201,1148521271623344298),(1202,508960089911664710),(1203,50583239729172),(1204,104465886945319),(1205,563012082405646409),(1206,140203505017054),(1207,846773497707356270),(1208,6107603021),(1209,68725987065885),(1210,1085497266528575663),(1211,62128984006692),(1212,1071984270166974681),(1213,32989308715044),(1214,103366643867802),(1215,68723235127325),(1216,15705358435),(1217,12282282143),(1218,17114734767),(1219,2089119),(1220,16980345019),(1221,54429852565540),(1222,30789077327892),(1223,1040435979809480854),(1224,571990141984759834),(1225,7010591510957521100953),(1226,7010591510958125162646),(1227,7382818854),(1228,8892402627797768020144),(1229,5704810525),(1230,1121515067961442473),(1231,131403384914083),(1232,68727060832347),(1233,138554573062228),(1234,122604070248551),(1235,53880298070055),(1236,4464440855001540362265),(1237,1053942376752324662),(1238,1058450378654703779),(1239,69826371133531),(1240,8892371076208338976904),(1241,2292152470062705267505270049783812),(1242,16040845439),(1243,279255616248537126),(1244,100066833408057),(1245,1148547113099706558),(1246,130857454854215),(1247,855787295844130979),(1248,128650444644436),(1249,46732599959577),(1250,16980476091),(1251,3758432273),(1252,828762948562706592),(1253,843831),(1254,828762948495548576),(1255,68727060840484),(1256,126451018530866),(1257,1135033556780425301),(1258,130857387499689),(1259,1013414382380908701),(1260,97314363261008),(1261,16711606425),(1262,16711491737),(1263,1085498367650930864),(1264,16711950520),(1265,68727060914236),(1266,68726725238869),(1267,68723235242013),(1268,15435849812),(1269,69825498406943),(1270,69825498374175),(1271,499930348655099951),(1272,6174711885),(1273,8389361693),(1274,8389402653),(1275,6510256205),(1276,92366560911444),(1277,88517196349520),(1278,188180185373013794954013704196),(1279,2271830445472209030954462866440196),(1280,16711876761),(1281,802875),(1282,140203772371034),(1283,6510329873),(1284,7181205540),(1285,136905372786872),(1286,21103076649220553042591711637287256068),(1287,62129789739085),(1288,1008921229187940551),(1289,571989592027619350),(1290,53332421550100),(1291,53332421550105),(1292,121502343847962),(1293,572015983460802601),(1294,727939572774482331711354249224),(1295,72846340934460285912662152),(1296,104465954168985),(1297,7181197362),(1298,1085498367919390893),(1299,1080992564704575596),(1300,572019282264465481),(1301,1135033561209864260),(1302,508965588677615657),(1303,756688305986535445),(1304,572019281995718711),(1305,53332421550153),(1306,2039961),(1307,16710844440),(1308,122608164405407),(1309,46733204062237),(1310,50583239729177),(1311,382846104259338260),(1312,68725584339012),(1313,16711999689),(1314,59379332751396),(1315,1139543212849717450),(1316,69825498677327),(1317,6174711827),(1318,571987942156083236),(1319,136355146301539),(1320,62129588314185),(1321,128658296299604),(1322,5704851476),(1323,8389402701),(1324,9187491959788853690504),(1325,8855491120847215517792),(1326,46733203898397),(1327,8634085102639039438944),(1328,12752183449),(1329,130857387499686),(1330,132506923622601),(1331,69826572542014),(1332,21103583714416332946942206356913963012),(1333,46733808050213),(1334,1144046262451945540),(1335,62129655504975),(1336,66524480495657),(1337,283757564930498568),(1338,127006345191593),(1339,1416267477408586064645015188729272055726391300),(1340,131957099831356),(1341,8389484585),(1342,1080990362929848404),(1343,68725987041339),(1344,16712007833),(1345,69826572116015),(1346,118479416146543790858043398),(1347,382838407677943833),(1348,1144014369366941753),(1349,900763910636969992),(1350,237713202851774099552966148102),(1351,30789077352456),(1352,3758432263),(1353,53332622811168),(1354,68725181620297),(1355,69826572148783),(1356,8389304349),(1357,8389533755),(1358,382838957031104537),(1359,12175256455500821782597),(1360,10872234009),(1361,91882531741305218944827432),(1362,68727597391913),(1363,725132872629583952),(1364,8560118009301235474568),(1365,1121528813870317752),(1366,1751954682080706564),(1367,7584202769),(1368,117269973957713831009583108),(1369,1013414382112473241),(1370,9372063014105919062136),(1371,3431477241615212757028),(1372,1144028117624897718),(1373,54431530131476),(1374,46732599926804),(1375,68725651447858),(1376,571987942693027887),(1377,1144046259231064148),(1378,1144037463138041982),(1379,8389492795),(1380,17114603703),(1381,69826572460111),(1382,8389238825),(1383,14831755284),(1384,544982288182951961),(1385,58830784782391),(1386,7181492279),(1387,17114603679),(1388,139100973129898),(1389,113262516879511),(1390,68726725189709),(1391,571987942693027871),(1392,1080992568865448047),(1393,89066952155161),(1394,1148550411970019503),(1395,819724956807454779),(1396,8855256880340144021558),(1397,138549740404773),(1398,100065759666233),(1399,819747498742341686),(1400,1040444774828761246),(1401,1080992568865448030),(1402,8634112146777865838632),(1403,1085497267535339696),(1404,11274977317),(1405,127006881996971),(1406,1053944575775580218),(1407,138554169589859),(1408,1085470876840091808),(1409,128654135623748),(1410,1008906380478488630),(1411,9372026984762365960366),(1412,74961702706727473638670504),(1413,8302030243598664433840),(1414,1008916275277758545),(1415,382836207648014361),(1416,123709957996697),(1417,855775199538364470),(1418,9408924974858400030896),(1419,1080992568865447998),(1420,68723637968938),(1421,900819989152989241),(1422,8634112156673470488634),(1423,1085491220154384585),(1424,12175278980096028401733),(1425,8120508433),(1426,6913015815),(1427,53882311516228),(1428,831929559901807478700528697376),(1429,14315177848892333588552),(1430,1144037463138041952),(1431,1013413282600845465),(1432,1013413282063917209),(1433,14315236392935354400772),(1434,46733808001061),(1435,53881774571557),(1436,123157785346099),(1437,76473450412164107768037529),(1438,1135039056016367700),(1439,1058448727910678691),(1440,8855446031524493582432),(1441,6577168421),(1442,68726725296165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2194715,get4 s2194715 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2194715 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1e10c8163033d 0x12da5a4c2830e89 0x2d2e24f88330262 0x4c25a6c6670c95) (w 0x7fc2ca4b4f814e 0x3722a6c54d132e 0x2d4601e8293082a 0xb2c12b823b0f35)) (q (w 0xa4c18e4b53856e 0x2d5e0a5849896ab 0x2d662b882fd0bdd 0xc52499c9330fcd) (w 0x2d341134b5b8462 0x4b409a80de969b 0x4b6253882481bf 0x209603f807d0b09))) (q (q (w 0x1d0a593c389164d 0x2d3a5aec77711d2 0x154c3de4b4f815e 0x154c3d64b5f8f6a) (w 0x2b9c3c54b618f4a 0x2d8e199870695cf 0x286e3b58a1b0f01 0x2d963de83330f59)) (q (w 0x2d9e57085450fd1 0x2da63f685490fe9 0x1d0a10ec21d033d 0x1d625b5c27504fe) (w 0x175a4e1c7711386 0xe642d94b6d83ea 0x245c3d64b6f8742 0x170614c85c096e3)))) (q (q (q (w 0x1f543e68b410fad 0x2dce36e87609683 0x5d418f81f50921 0x6dc0dc815f11b6) (w 0x9fc00d4491846a 0x1d743a2878916eb 0x171620e85c496ef 0x17025bccb3d0f79)) (q (w 0xef41f645c1883a 0x26042db4b7b8b66 0x2dfe04c810696fb 0x13a342c2930d09) (w 0xdfc54f404f83ee 0x1a3e236868e953f 0x26321bfc37f1641 0xa1c4e6498d8502))) (q (q (w 0x289629d8a24939b 0x70a590c4c116cd 0x11d42c041c380b2 0x7ae2e981ea8b03) (w 0x10a0ccc57f0331 0x58411140438bbe 0x174e503890e8447 0x2712487c58b1641)) (q (w 0x11ec0ec41eb83d6 0x66617e81989643 0x78a111c22302e9 0x5cc41941e38ab2) (w 0x2bc1fb42fd8a46 0xbf440786411067 0x11041fb4b6793ee 0xf9c44c4b81815e))))) (q (q (q (q (w 0x2e0e5258b4a9133 0x1a2a5c2c5450f69 0x22a42d5468b8016 0xfac45f48a98b62) (w 0x124400748bf89ce 0xa544ce4491852a 0x26561468994933b 0x1ad2574cae90f09)) (q (w 0x179c2f182d70a86 0xe40b681a88d6b 0x16ca0b6c60711de 0x2de43d943e787ce) (w 0x2e1e474875896f3 0x22f20a7c10d029d 0x7cc0bb48bd8186 0x1dfc28887809713))) (q (q (w 0x173428a89329717 0x2dd43d549338b9e 0x1eec5c6c7570ede 0x2e460f58988971f) (w 0x24ca5c9c277125d 0x1cb44084933856e 0x1eca408c6bb0dea 0x1642a04b9596be)) (q (w 0xbac2f8454180b6 0x1e1c574877c972f 0x1d3c1a787529733 0x2e760fa81749737) (w 0x13a424885c10081 0x170625385008923 0x1e8a5cdcb9b0ead 0xf1426a4b6196c2)))) (q (q (q (w 0x160c2684b9f89a6 0x296c3eb4ba189aa 0x2e8e2a387b494b7 0x1eb43b88b750eb1) (w 0x29143d24ba58f7a 0x1cc41384d2974f 0x6943af4ba99742 0x2e9e4728ba69757)) (q (w 0x14ce0e285330a11 0x2eb619981710ebd 0x1e9a5d1cba30f6d 0x2ebe3a9876b16ea) (w 0x1fc246bc8d70015 0x7e25d8c7e50a2a 0x6ae11883150356 0x7e6179857b0be5))) (q (q (w 0xe0e1c4838308fd 0x1f7a042c18f0109 0x17fc18d4389912a 0x2c3658687b68bff) (w 0x2ece3e781a50ec9 0xb1c0fb810d05a9 0x1e22086c317063a 0x2ed63c5878f12ca)) (q (w 0x1e025dbc3330f51 0x57c0cf4bb984f2 0x58c0cd419f8d0a 0x2ed65da87949777) (w 0x2d525b9cb730f15 0x22b41314b55828a 0x14962928adc915b 0x17c2346c00b0d19)))))) (q (q (q (q (q (w 0x7dc18d4add85ee 0x2edc3dc41f783e2 0x46408b8264977b 0x9962a3815c822f) (w 0x23da5dfcac70f19 0x2f0647284a11686 0xa0c11f80a104b1 0x64411681b69787)) (q (w 0x2f161d084548323 0xa4c01e819f036d 0x1a140c68174833f 0xf411a82931362) (w 0x6ac20a80de82eb 0x5d40fa81e903e6 0x26c43428071028a 0xf41498191046a))) (q (q (w 0x5d627185bc81bf 0x1a9a0c8c4ad0b6d 0x6ae2eb85d5059a 0x1f243ea842d0f75) (w 0x64c3fe41e98e16 0x2f1e06180dc859b 0x2f262ec85370d4d 0x178a558c5211561)) (q (w 0x1eaa5e5c7f516d2 0x19d41fc8bcd8666 0x1f2428a87c2979f 0x240e48187f497a3) (w 0xfd24d5c9ab0f09 0x11743e44bd38ffe 0x15244d74bd58fea 0x2f663be878717af)))) (q (q (q (w 0x16da04dc09b157d 0x23bc04d824d155a 0xfd40f280ff0716 0x267204dc6910b96) (w 0x155427f424d8832 0x2ac1fb436f86de 0xe2e5e683f48157 0x21d22aac11308ad)) (q (w 0x71440f4875881a 0x139c50f41c580b2 0x104c016499d8832 0xc4015899d08f2) (w 0x105c06e402d8016 0x245ba829f052e 0x2c307880d0056 0x2142016c02d0d16))) (q (q (w 0x2c015802d09d2 0x10d448b402d80e2 0x2941b2860f01bb 0x2c273868b0e46) (w 0x104c19c4851805a 0xce448b868a8673 0x2943078365086a 0xac016872310a2)) (q (w 0xe72016c00b0062 0x1164016800d035a 0x2c01880090816 0x28d4474829e805b) (w 0xb423686b1085a 0x183c01880090816 0x1c8a016c00b0e46 0x1a2c005860f1466))))) (q (q (q (q (w 0xb420786b10826 0x6b63028bc8805b 0xce611a84eb1331 0xd9e1f584eb06cd) (w 0x2441b3889d0019 0x102c22c868f0ffa 0xac0048071081a 0x1a42428c00b0062)) (q (w 0x2a8414f4999856e 0xac00488b9133b 0xae428868b0016 0x2c01584111339) (w 0x183a015c8510d16 0xac358800b1466 0x245a848518e46 0xa7a345c8510d16))) (q (q (w 0xac358800b15c6 0x1202015c68b0e46 0x6aa0d9ca490366 0xb9413841ad835a) (w 0x8ec4af429f8da2 0x1b464d787228d17 0x257c428c2391625 0x2c004807105ae)) (q (w 0x267440c829e933b 0x2034140800900e2 0x19dc01688710056 0xfd2438c00b0d16) (w 0x23c048499d8706 0x16da50fc54310e2 0x2403884a110a2 0x287c2f282d70016)))) (q (q (q (w 0x3fc0f2894e90a3 0x1ac2550c25904aa 0x1a3450f81430da2 0x150c04746b190a2) (w 0x10c43880910bca 0xac406800b0cee 0x11943364043805a 0x1494407466d8016)) (q (w 0x19b43fc860f1532 0xb7c2b0800d0412 0x178c093829f011e 0x240388a1f0bca) (w 0x2c33586550042 0x1ac41b288710122 0x146c2e540098086 0x147416085cc8043))) (q (q (w 0x2453d868c8087 0x1ac41b2802b101a 0x2442b4808e8013 0x23e004839d10e2) (w 0x1a3404781a50019 0x1c4004839d0396 0x2c01888710122 0xb2004c02b101a)) (q (w 0x1b3c2bc800b930e 0x1c6528877e801b 0x1d1a047c42d1255 0x2e143db40918666) (w 0x176422986ec8397 0xd961498868853f 0xe762f1820f0bcd 0x146e23b847510e1))))))) (q (q (q (q (q (q (w 0xd9e20d803d06cd 0xc6228ec1e703f9 0x15ac00445258d2e 0x137c33c456d8ada) (w 0xba418d460f8326 0xfa42d44655858e 0xe3c283466b8a62 0x158429885ad0cdb)) (q (w 0x1ec03c80088a63 0x25643e2407780ee 0x151c3f540798f86 0x1de4216877a80f7) (w 0x134c5cf85868cef 0x11541188b308b0f 0x6bc18f445580be 0x1a361748008835f))) (q (q (w 0x11fa358c2e90559 0x17343e446d1961a 0x203622e87b08ddb 0x21463ac85470ea1) (w 0x21a617a82f310e1 0x1f7a438c1cd0565 0x8e45c949879796 0x2b8e23b8008943f)) (q (w 0x237644585f111ba 0x1ec2589c9170f4d 0xa5449846d18da2 0x2e1621687ca96a3) (w 0x1ec25c9c1390011 0x1d9443b87a116ea 0x2e7e51a874d10ca 0x1424286839506f1)))) (q (q (q (w 0x18662ba8618872b 0x61624f84a50309 0xe9e2a583a70b25 0x2f0c12e8103100d) (w 0x2b41418057096a 0x15e056852307f2 0x152e2b285670011 0x22146c28d1325)) (q (w 0x209c205456788e6 0x159e2388566904f 0x15e436482ff0011 0x17645e285d685ff) (w 0x24604887488d93 0x264e0a6841b0939 0x17bc23882170011 0x85e17888c515ae))) (q (q (w 0x2722238c5671189 0x14e42ea49c9845e 0xbbc2928451178b 0xc1457b4bc9829a) (w 0xb4439b4af78bb6 0xf8c208849c8e6f 0x27245e480091797 0x5345e54bdb829a)) (q (w 0x53440289409797 0xb5648082d49283 0x106c37b80d70222 0xc6418e81ef1282) (w 0x2f2c00482ef017e 0x24060a689c917b6 0x44c16ac1ef05a9 0x2fc5e48319063a))))) (q (q (q (q (w 0x1d04480814d05de 0x53416a831c817f 0x16ba16ac1130e82 0xc143b889419176) (w 0x13c16a82d705e2 0x2fc00483e31202 0x2fe3a0814d1392 0xc6417289450eb9)) (q (w 0x2404215876f017e 0x1a9a05fc741029a 0x30c05f42d58e6e 0x1d040a6890105aa) (w 0x1dc405e875c817f 0x9a439bc2f105ca 0xc7418c81ef1232 0x1d040a680bf0e6e))) (q (q (w 0x7be5108740817f 0x9cc4dc8283017d 0x1cde28a8768817f 0xb94139828303dd) (w 0xbc453041ef9372 0x26e40f7875d0002 0x2fe05f82830e82 0x7be11782f30639)) (q (w 0x17c4480c2f50011 0x222c48088dc9233 0x119c1bf48dd9026 0x6f4321866700de) (w 0x84c2d5437f875a 0xc345b74213843e 0x17542eb86970b7a 0x22a645b88a88ccf)))) (q (q (q (w 0x1d42480c9c30f79 0x17aa4e1c8e9119e 0x24044e187af08ba 0x240446787ce9203) (w 0x150c2b682e90cb2 0xb5c20980a51152 0x13c2158a810636 0x43c29d852f0a7e)) (q (w 0x21142dd86670d3a 0x12e44e18af89203 0x220c3bb49c39302 0x17ac5b082390efa) (w 0x17ae18d82d71386 0x11743e089350ec5 0xa5c5d285eb173e 0x10ac287884510b6))) (q (q (w 0x1a74087853f009e 0x14bc48085bd0a76 0x29643280a50cce 0x2409d840509a1) (w 0x270a09dc37b0bf6 0x25e409d44058cb2 0x8bc1848b91080a 0x16ec20b828b10ca)) (q (w 0x10ac29c850f0b7a 0x1a7408781090a5e 0x199c05285a50b3e 0x4ee11d875c814b) (w 0x101603f807d0b11 0x199c34e80a51199 0x1d7400d8788814b 0x20dc3d7401b8f16)))))) (q (q (q (q (q (w 0x1de42f5c7630e96 0x1d0c5ba87748bf7 0x1ef2333c75b0eee 0x20343d7488395ce) (w 0x1d9c5ba874e901b 0x1a5c354831e919b 0x1e7a480c5390b46 0x1ffc1998091142e)) (q (w 0x24042ea842b07ea 0x29427389db0516 0x270e228869692f3 0x24042eb85d512f2) (w 0xb52480c28b014a 0x23343d1448d891a 0x136c273895f119b 0x199c11c80a509d2))) (q (q (w 0x240405284e709d2 0x18ac3a044e9946a 0x25e632c895e9203 0x13a405284db10f1) (w 0xb940f5889690f3 0x1a2c3d941eb90f2 0x1e2c05284db10f3 0x2c1a052c4e903d6)) (q (w 0x285c3e641eb8912 0x1ed2244c74f0f82 0x2e143de44e993a2 0x21041fe88c4912f) (w 0x27462538a029393 0x21a43c785790f9e 0x1f3a4edc5f1172e 0x276c28d86cf1076)))) (q (q (q (w 0x146e3e6877b0472 0x23ac41349db9392 0x21bc207846d11da 0x1f0a413c07715ae) (w 0x16dc2538751142e 0x1eca476c65909d2 0x209c4ed88ed0912 0xbcc0048579172e)) (q (w 0x23b64e485f105ea 0x10b42448ad516b9 0x1ddc11c84e88913 0x2c3c3b144898912) (w 0x13a63a587af0ef2 0x12243da8a170ea1 0x17bc4cf816709d2 0x2414a86cf05e6))) (q (q (w 0xff423b84750b7e 0x272403b89db11da 0x1f421fec8dd104e 0x20fa244c7cf0a22) (w 0x7241ca44e98692 0x2b404841c980ee 0x1d6241fc3f707ea 0x1fc27448ed9736)) (q (w 0xad443f82ac89d3 0x211a0e3c1c705ce 0x21fe03f814708de 0x2e3c2fd89e516e5) (w 0x7240e389db914a 0x102c27484cd0012 0x276a266c0c700ee 0x2435681c70aee))))) (q (q (q (q (w 0x13c4266840708d6 0x9cc431884100ee 0x103c43f85bf052a 0x5dc5c48b6c899b) (w 0x211c18785d88d5b 0x2bec0e084070d4e 0x1dc004819502ca 0x11ac274416590fe)) (q (w 0x133427886ad02ca 0x16fc14a884110c6 0xe842d74165881e 0xf14189814b08ae) (w 0x31c205849b0926 0x31e03f846b07c6 0xfa42d385551191 0x23ac09584970936))) (q (q (w 0x294431840f0816 0x267c0e48b7c8257 0x65632c800900ee 0x1741bc81c316f9) (w 0x71c32c819502ee 0xd2c095846f0012 0x59405284db018e 0x218c42085bf052a)) (q (w 0x1d42063c077081e 0x199c095c769106e 0x5965d2855316be 0x1d120cac8cd0f65) (w 0x2e3c2e782bd0036 0x1ad40b285e28037 0x59622e8195174a 0x2e942fd801b173e)))) (q (q (q (w 0x21042df888104e6 0x2940f483fd00ee 0x2e920e0c865018e 0x1dc5cf84c102ca) (w 0x21942fd80c707fa 0xba449989be82cb 0x22dc3828ba109aa 0x1dc0b2819509b6)) (q (w 0x2945c781c107fe 0x1d920b2c865018e 0x6c5b5875d14fe 0x2945c781e902ca) (w 0x6e43285fb018e 0x223c0008b770f15 0x31c1fe801b0516 0x6e0e0840110ca))) (q (q (w 0x5963e58a170eb1 0x20fa047c45d011d 0x28a43e14195885a 0x23a421581e90d9a) (w 0x6543e2874b0f3e 0x164a0cac01b018e 0x10ac0f485d50a1e 0x203458686d10f6e)) (q (w 0x70e40686d08383 0x70c21586cd03d1 0x31c0ca81c11746 0x5943de401b8036) (w 0xfe200dc3fd0036 0x59605687b10ffe 0x6c3d881958e9a 0x31e51a801b818e)))))))) (q (q (q (q (q (q (q (w 0x70620b8291178d 0x1bda0e1c46d0bd9 0x1dc14881c1117a 0xb3c07741c18036) (w 0x161410d8963056a 0x2b742f783c7104a 0xbec00441c785ee 0x86e0d287708393)) (q (w 0x1eb215ac7e90fde 0x1ef43f487ef14a2 0xbde20e8a00859f 0x1f5a067c299019d) (w 0x10c217dc7cd14be 0x208402681d308be 0x74e32b865d0c2e 0x1f12187ca170f6d))) (q (q (w 0xc4e3db8753142e 0x1f141e2c42d1625 0xc4c14c89310f6e 0xd1c48580768533) (w 0x30c45880768627 0x27c51f42918522 0x1ac2af43fd94b2 0x1ac4077406b80d2)) (q (w 0x9d454742b38566 0x8540f6417d82fa 0x43c0f8805e83db 0x175c1d08319062e) (w 0x7c617282cb1312 0x1e021ffc9ad00ed 0x8ec11c879503e2 0x101e48d85dc8803)))) (q (q (q (w 0x105e0a6841b0929 0x7b618f81ed0631 0xdba218cbd5130d 0x127c1d3436f894e) (w 0x1f7c4b587b2874f 0x29c12c44958f46 0x79437744cd847e 0x249425d8a090d02)) (q (w 0x79415844d58502 0x96412e88070b6a 0x19d2274c281131a 0x24ec240409b8136) (w 0x1bac534455588c6 0x2ae22480aa8bbb 0x17ee23780c110e9 0x28e418d82210055))) (q (q (w 0x14fc5ab814b078e 0x16cc297853b0d3a 0x8d41f584eb0672 0xbc414383168057) (w 0x14fe59389f08a77 0xc7232bc8690be1 0x16fa333c14d0512 0x1e2220fc297083e)) (q (w 0x19642db46ad922e 0x97c4bc87908d63 0x20fe20c88408da3 0x211e368858f0ee5) (w 0xa2c35684130b7d 0x1e2c21686d10ee6 0x1ab63c688470f1e 0x31a368c8630f1d))))) (q (q (q (q (w 0x1b4635686d109c2 0x1e2c368842d0f19 0x211e0d2875c8da3 0x1e243c586d1122d) (w 0x24fa356c6ad1486 0x2ada368c41309c2 0x5341b248b18966 0x233626f88fc9193)) (q (w 0x279a475c289165d 0x2b7a485c23904f2 0x12ea48dc2790472 0x156c319493382d6) (w 0x5cc25f455b9136 0x159a25fc8ef1562 0x1d2319c69515ca 0xf842d4489b8ad2))) (q (q (w 0xeec4b043e189ba 0x17ca49fc5690b52 0x14543a845f38ace 0x1dbc13f875692c7) (w 0x258c13f873692f3 0xbbc004497992f2 0x28d45d8498785da 0x25e43b7898d8502)) (q (w 0x26b628a87a4933f 0x1cda4edc5150f69 0x25e64cf8979131a 0x1f3a4c6c41b1009) (w 0x14ac408499f8a2a 0xe641f649e78a2a 0x1fde3fb807687db 0x1da0c8c2430321)))) (q (q (q (w 0x90e1a480c511ae 0x15b4004822f0b55 0x255617a895491af 0x1a862b686a111ad) (w 0x26a500c0010d59 0x14543ec409b886a 0x16ac1de85889453 0x2f4406e89da8b13)) (q (w 0x13741894a598b8e 0x135a52fc7030627 0x297c4d644d780e6 0x1dc4c3898e94bf) (w 0x15ac2b680c5131f 0x5c44a54a618e06 0x258c0bc828b1762 0x2ec4c1826b0e6e))) (q (q (w 0x29a652f85c704da 0x2984486c90d00ed 0x2a061ce89e694ff 0x2a3e235846f0011) (w 0x29a24aec95d14fd 0x279a534c95d018a 0xe1c08d80f981f2 0xd6443985e701a6)) (q (w 0x2ec439b8035050a 0x9cc26d84df12c6 0x7ec05a82430186 0x1b8c004827104d2) (w 0x297c38185c714d2 0x257453f83490676 0xe1c43e80f88237 0xa141ac80d314e6)))))) (q (q (q (q (q (w 0x258c5d88737006a 0x30c13984db09be 0x9a40fd80b50486 0x171c371800904e2) (w 0xd2419d8a5f0e06 0x3e608d895d14fe 0xd40d386c506b1 0x46c05d89628237)) (q (w 0x9ac13987030a1e 0x297c062827102f2 0x1cdc267833b14c2 0x3e406282710326) (w 0x160205dca7f12ba 0x240c2fb825f0332 0x29842e3895d0176 0x3e611c8ac08177))) (q (q (w 0x137408dca591359 0x27b454041998e06 0x3dc21241a78a52 0x235a0fdc43b0b9e) (w 0xf2c0294243927e 0x240c5e8822f0b5a 0x1a844cf85c70486 0x1c0c2b6850f0332)) (q (w 0x1c0c0cc88b680a7 0x69a029c0530012 0x117421789731492 0x2f442e380bb1356) (w 0x11fa121c5c7034f 0x16a422c842f0796 0x90c481895517a2 0x664381850f0b8e)))) (q (q (q (w 0x11cc4aa424380a6 0xb1c07682ae84d7 0xe7c16b82d915fa 0x1cb4135890301f2) (w 0x8cc28a805f0dea 0x16a42d5897907d2 0x143c121899f11fa 0x26ac26087030b16)) (q (w 0x4540cc85c70176 0xfa432a419980a6 0x279a121c1470b42 0x2f4433a846501fe) (w 0x126421585cf13b6 0x2bf422c82df0486 0x171c40085e30bca 0x1c0c2a181150a52))) (q (q (w 0x14c05d89ab028e 0x1c0c0cc85691206 0x69c48140538b8e 0x171c38181990ad2) (w 0x17b2029c053133e 0x6662cd80bb8ace 0x2e4c284bd0015 0x26b42e380dd17a1)) (q (w 0x90e38188c3034f 0x47c1d781fb13cd 0x179c1ce84250846 0x240c21a85290bc6) (w 0x69c1f5841b0c66 0x1c0c28785c717a2 0x69e4ed824308b2 0x27ca0fdc0531451))))) (q (q (q (q (w 0xfac39d42438876 0x10d44744271846a 0x2f440d3896313b6 0x11d457141a78b8e) (w 0x1c0c2878ae5050b 0xadc553831a855f 0x21a4142822f0b9e 0x116415783cb0776)) (q (w 0x2f44217870303f6 0xabe0d3899f0b8e 0xabc25e865703f5 0x27fc24242af8e06) (w 0x19bc594438792e6 0x118c2ee8821088a 0xe1e2ae8051070e 0x177422280fb0b9d))) (q (q (w 0x14ac39683871276 0x14a4381858b0a2a 0x7ec028834d115e 0x267c2e382af1206) (w 0x14c4c08b25034e 0x22f403b405383f6 0x46a0d3c28701f7 0x834262405380a6)) (q (w 0x7242f8411b8996 0x7ee17282688393 0x8363a580ad0f5d 0x159a134c239119d) (w 0xabe2f785ed05f2 0x72217cc22115b5 0xc5bf41c98ace 0x103c38540b18162)))) (q (q (q (w 0xebe19987b6870f 0x1dec3eb8a5b1001 0x10ee5b487de8777 0x1f7c3f685450fcd) (w 0x1f044d086fa888b 0x2b842a287e1104e 0x1f0a239c4e1088a 0x1fa441386fb1342)) (q (w 0x13842228ae108e6 0x11d62a184c888e7 0x11cc3b589350fb5 0x11ce27084ed114a) (w 0x1ab43f18ad30fb5 0x150c57087ef00ea 0x2b843f784750f02 0x1e8c2a287a488eb))) (q (q (w 0x12564c084948997 0x260424a896b0395 0x11cc23a84cb088a 0x11d648787e0888b) (w 0x1eb43f78a510f79 0xebc383449588e6 0x11cc24a85470f4e 0x204c14243af914a)) (q (w 0x11142a185ed08e7 0x10d43da43af875e 0x1f9c3f187c31142 0x237c3de43af875e) (w 0x128428884e10f5a 0x11163f487ef08ea 0x17bc2f682f30509 0x1114265c543092b))))))) (q (q (q (q (q (q (w 0x133e51a8bae888b 0x16fc29e841d0d91 0xebc14b89c50596 0x1da43d28b750ea2) (w 0x13845d184cf0a8e 0xebe2228ae109c6 0x151c57084e3054d 0x138c26783af088a)) (q (w 0x11145d18ae109c2 0x10765ba8768875f 0x11163e285470f85 0x1da442888371745) (w 0x211443382970efe 0x2b842ef83af0b7a 0x133c5d145818a8e 0xebc2a188870b02))) (q (q (w 0x218c52d829915c2 0xa662c085df075e 0x132e14c84cb0fdd 0x1344269834915e1) (w 0x125423a44cf80ee 0x11d626582990a86 0x23c4445840309ad 0xb3c2dd85ed0bde)) (q (w 0xebc52182990a86 0xa5415a429988ea 0x1dc215ac40f0b7e 0x86a167c7e1126a) (w 0x1f5c06587ad16a2 0xad43f487ef0532 0x22fc34787128437 0x24d4436850f0fde)))) (q (q (q (w 0x50c10d42b58ee2 0x1f8415a87f5014a 0x3743e542b5803e 0x37615a87ad0f7a) (w 0x86c06e81430fe9 0x2d9448f40dd8b16 0x22043f082b50ee2 0x37606e87ef081e)) (q (w 0x1f5c3de8897122d 0xebe3d680dd056b 0x1f5c44b841f170d 0x3763de80dd075e) (w 0x172a1d7c34f0f81 0x100e1a7851f13a6 0x7ce0f9811100bd 0x3ce3b180f30f19))) (q (q (w 0x25dc0ee8aad02d9 0x107e0b88281129e 0x11d611e880707e9 0x12ea123c4a5048d) (w 0x64c3444495966e 0x116c23f44cb89ca 0x11d425743cf879e 0x116e52587010b96)) (q (w 0x292c1fa8b81100d 0x17402c845688eb 0xc74027897480b3 0x12be117814d165e) (w 0x1c744a284350e41 0x41c52e842689af 0x1bcc25184b101ca 0x135c15e823b1406))))) (q (q (q (q (w 0x39628a85290a56 0x1a2c3d986910f81 0x7a44a24427857a 0x9cc0ba44b18b8e) (w 0x83454e82570ec6 0x1ebc15e823b0e96 0x136c54d87c482eb 0x17420bac1750b8a)) (q (w 0x1afc37c843501ca 0x2a6c50582bd0f6e 0x2be2072c42702ea 0x95c41c86dd145e) (w 0x9cc14a82bd0476 0x3962588a3501ca 0x170a034c06901d5 0x212c3e24175852a))) (q (q (w 0xaf4563851f0fa2 0x6ec49c82a4884f 0x6ec28444b18a16 0x143c2f782d71632) (w 0x6ee56380530ac6 0x1b3c53c4427884e 0x29e2294c2bd0376 0x220ddc2bd0376)) (q (w 0x16062bc852b95ae 0x6ee21385290376 0x1602213c5730385 0x22ca0fcc46d03f2) (w 0x24a294cac70476 0x47c58c810b00d2 0x8ec05385b701d6 0x41c21a8a99158e)))) (q (q (q (w 0x18c431286430162 0x1c0437986030c2a 0xe3400984d70476 0xaf42e78101158e) (w 0x14c27a82bd04b6 0x2cca034c23b158e 0xa0c05086fd155a 0x39426b85b700d2)) (q (w 0x2b1c1c6801312f6 0xaf412d85cf0202 0x8d433340698476 0x1dec4648aec8127) (w 0x28614080bf04f2 0x16c4373804f0039 0x2cbc00ec3e3077a 0x106c37b40b1829a))) (q (q (w 0x1a2072c0d701b6 0xad43d640698a52 0x372080c41301d7 0xa542df400f801e) (w 0x40608080dd020f 0x1fd2085c17501b9 0x40446f81430a3e 0x1fbc10d87bd0f5a)) (q (w 0x1f8424f840f001e 0x103c085400f8202 0x40406e800f09c6 0x3e06e8101049a) (w 0x89a06ec23100bd 0x1664398410191c6 0x316062895a8217 0x1c220bac33306b5)))))) (q (q (q (q (q (w 0x9d413f87110522 0x86e5918735138e 0x1082113cb230e69 0x20c212dc7190666) (w 0x16a41c7827f8d2e 0xa462b0852f0a0e 0x172a082c1050d31 0x2b406a42b580a6)) (q (w 0xef638480d58e3a 0x1c2438e80ad1195 0x22443b8719146a 0x108415f87308843) (w 0x16fc13989c6857f 0x152455744218832 0xafc39c80a50e62 0x114024821b033a))) (q (q (w 0x184031804700ca 0x14a622e8af289af 0x1ce40528aaf0e61 0x10b42414581857e) (w 0x150c2f684590e3a 0x1c94044808d0b02 0x135c39e87210842 0x209c51987248843)) (q (w 0x1c7439084210e32 0x1cf42a485808843 0x12410d819d0842 0x18c0238065008a) (w 0x1ce4052873100c2 0x1c7210dc227057e 0x3ec386422784b6 0x2a2a12dc2730436)))) (q (q (q (w 0x1364446833b09ca 0x2342a487290326 0x150c10d870d010e 0x96c1418708857f) (w 0x12641d08b1484b7 0x7bc17a85670012 0x217424c41ef87d2 0x96c13c87108743)) (q (w 0x1cf422e872084b7 0x10865038459118a 0x35215fc2bf155d 0x35612d80870112) (w 0x2d406980c30e11 0x1c3404284708907 0x21621087250436 0x21c04480930779))) (q (q (w 0x1cc21dec21b0e1a 0xafe12d83bd057e 0xef6172868b0e29 0xef4394848304d9) (w 0x1c340438089057e 0x1084392825b0436 0x18d2042c0850e7a 0x14e434b40878526)) (q (w 0xae138802b0113 0x20044db84c30b6d 0x1c4416c824104b6 0x21a418d426d810a) (w 0x13ac11a86a9118e 0x1cf42eb850f0216 0x1c34045808d04da 0x12c4396410b8436))))) (q (q (q (q (w 0x150c2a485450e7a 0x2342cc8aaf0a1e 0x21438882410116 0x8d434e83e684db) (w 0x208c136873109d6 0x1a5c169821b0e1a 0x1ce2085c10b056e 0x21a085c10b00d2)) (q (w 0x3543844087846a 0x35610d870d010e 0x150c2a480750e79 0x1c5406a87310b2e) (w 0x356045808d0216 0x6642cd856f0391 0x3543fe87288217 0x356113821b0e1a))) (q (q (w 0x2142608b470a11 0x666557854301aa 0x1c340e4c18d00ed 0x66439480d50436) (w 0x166428785110e5a 0xc2045c08b011a 0x137c38280d5031a 0x22c398821b0e1a)) (q (w 0x2145a382ac8063 0x19f2046c0d50062 0x2145a3808d0592 0xc40ce89970a86) (w 0x19402280d502f2 0x11c024806100c6 0x6661658830811b 0x23416b823904c5)))) (q (q (q (w 0x3540bc80850e22 0x24e439e408d84b6 0x23438a806d136e 0xc40ce89970a86) (w 0x3540bc80850e22 0x1840318065008a 0xc612d80470092 0x21438888170e29)) (q (w 0x19402288110942 0x11c024806100c6 0x67449b8996810b 0x3540bc889b05d6) (w 0x1840318065008a 0x21439e80470092 0x21604587310062 0x21447f81c90e51))) (q (q (w 0x19402280311022 0x11c024806100c6 0x35410d870d02f2 0xa5449882268063) (w 0xc439a821b0e1a 0x4432d803a8063 0x111c4f840118062 0x6e40c688da8077)) (q (w 0x2943e34045836e 0x137414840478f8a 0x18627588fc8093 0xb2c3cb868b0fb9) (w 0x18e29785d7014a 0x1d5405980c101ad 0xc341888b750012 0xddc1c785af045e))))))))) (q (q (q (q (q (q (q (q (w 0x1ea43dc869705a6 0x233437b80a50eda 0x1242b0852f0a0e 0x126031852f0bae) (w 0x224a031c1cd00ed 0xa12013c0270052 0x245a032c8c516b2 0xd5c3724085887e)) (q (w 0x290c37080230052 0x1fda045c0270de2 0x2ce272808d868e 0xa405983570dc1) (w 0x1b9401386f10046 0x1bf41408a908047 0x8c36b40278116 0x17d40044023804e))) (q (q (w 0xa60a6898c804f 0xfac34a84af151d 0x35623684968117 0x106c0a6808b1009) (w 0xaac07b811c8117 0x25cc0d940d7854a 0x147207bc023073a 0x75c27e419d8422)) (q (w 0x190c2db89910556 0xed4314806f013a 0xb645098ac115be 0x8c120880112a2) (w 0x12f4013409d8062 0x6ce1f88360804f 0x16f42df841309e1 0xc401181e2839b)))) (q (q (q (w 0x78e01888ee83af 0x1842108c031101d 0xc4026421b8062 0x89e0188614809b) (w 0x1ba117c0310c05 0x2082037c0230062 0x187212dc0310046 0x1fe2136c0230062)) (q (w 0x17e2148c0230062 0x8c30042a58046 0xafe01185fc8557 0x18a2003c023000d) (w 0x26ca164c0230062 0xc453b43578046 0xc422543778046 0xc40118a0c876b))) (q (q (w 0x8c0188a84877b 0xc401183fa87cf 0x8c018832a87f7 0x1086011882e8657) (w 0x54a225c0310c81 0xc409841538046 0x8c39f41318046 0xc438b446d8062)) (q (w 0xc41eb44718046 0x8c55643d78046 0xc4011839e8907 0xc40118a8c873f) (w 0x12c601185d2895f 0x12f601880231695 0x130e0188023169d 0x1a020b6c03102d9))))) (q (q (q (q (w 0xc45b344d78062 0x13f60188aa089e3 0x14760118031100d 0x15be01180311705) (w 0x15a2c0c0311561 0xdfa02bc0230062 0x17721bfc0230062 0x19422cdc0310046)) (q (w 0x13a22d0c0230062 0x1352274c0310046 0xc40e944d58062 0xc404b41d38046) (w 0xc425f40978046 0x8c018809a897f 0xc4011841e8137 0x16c601889fc883f))) (q (q (w 0x116e011803108b5 0xc6011803108e9 0x78a011c0230405 0xa940f1420384b6) (w 0x1e003863088eb 0x1e0a2e2c2ab04d9 0x174e4dc876d04ea 0x13f203dc07b0fc9)) (q (w 0x9e43bf45dd8a2e 0x40c1da45ed8fca 0x154c35d410383c2 0x188a2f8c6cb0d6e) (w 0x17d60408287130e 0x165203dc29900f5 0x96c1dc429991c6 0x17de31082908773)))) (q (q (q (w 0xdd22fcc66503c5 0x4e438d45f78bee 0x1fe03f834a8bfb 0x60a1a5c6970bb5) (w 0x1b22300c26d0c76 0x1f0a29ec5d70a7a 0x259c3cf45d794ce 0x1d2a301c0ad16a2)) (q (w 0x180e3d7860313ba 0x1242308c60b04d9 0x1f241a787c5069a 0x180c0f48827001e) (w 0xd3c126879e869f 0x170a1a7c60303d2 0x1f042718295070e 0xd3e30187c9069e))) (q (q (w 0x13b43e18a510f3d 0x10ac14a85bd0d9a 0x16e402387af0c06 0x2dd451b4047869e) (w 0x21021a7c0470ec6 0xd3c3cf83878826 0x11c51a85ea869f 0x11e3d7834f0ef2)) (q (w 0x1d8a1a7c54f0521 0x29ec3b14491834a 0xb94082897c89c7 0x1efa082c28b111e) (w 0xadc29e43ef87de 0x16f637b89268b73 0x283c2ca81d302a1 0x4b62a2812d0b82)))))) (q (q (q (q (q (w 0x2d520a8c2811239 0x137c45441d385ea 0x2bc23a4545846a 0x187c14845c1814e) (w 0x7a41c587ba8b87 0x7322f5c8270717 0x138427384ed0516 0x28b43f341cd8bd6)) (q (w 0x1dbc3f681cd0f0a 0x3427087df09da 0x2eea0e6c5eb09ce 0x7342dd42198432) (w 0x24aa0e6c5eb0826 0x17ae3ea81e917aa 0x12ea301c25b1655 0x21f430146158906))) (q (q (w 0x1eec41b876e8c07 0x187e4af87de8c3b 0x1e143ab81070c39 0x2f340d08a2a8c3b) (w 0x41c3b746238f76 0xff43dd46238c46 0xa5c0d086f70f56 0x1fb40e687ab0bd6)) (q (w 0x2aac3c2861d04ea 0x9d6311861d052e 0x188c13a80cf0edd 0x103c1c540cf8c3a) (w 0xa42067c1c1019e 0x20fc0674275873a 0x187c00f80ce852f 0xa5e14b87850472)))) (q (q (q (w 0xa5c3ea8a430861 0x33c43b80cf039a 0x1f6c0d287d8819f 0x7c5be41cd8ece) (w 0x16ec276875b0472 0xa5e0a181a50832 0xa5c3b488190efd 0x16fc1398143039a)) (q (w 0x7c20c85bb09da 0x286c3f14297814a 0x50c0e6800f052e 0x106441385bb09da) (w 0x1d6a14bc0a5003e 0x1ab416c8b8b126a 0x73414b82d71722 0x7c00780a50286))) (q (q (w 0x10642dd84ed104e 0x33c20c8841052f 0x219c41d87a28717 0x1e9c3d2823b1756) (w 0xff605281430c56 0x1d443a9809111f1 0x50c17b80a507fa 0x1d8414a89e08123)) (q (w 0x1ed405287b7034a 0x2be425c43fd8286 0x128420785bf052a 0x2443db87b51382) (w 0xe2c05281430d5a 0x219c20e4091819e 0x16dc46789810ea2 0x23442df440f85ee))))) (q (q (q (q (w 0x1e940d2875f052a 0x11ec052840f0f4e 0x1dda14ac1ad07fa 0xff63bf877516c6) (w 0x6b41fe82390529 0x41214ac1ab0a1e 0x24414a83fd8596 0x1d7a048c0cf0716)) (q (w 0x10d45e942959202 0xf1c09b438b808e 0xa2c56e81fb111e 0x21dc1c5413780ea) (w 0xa2e521838a83f7 0x174415e81370d59 0x1c2c0fd87d10a3e 0xe2c491877a8717))) (q (q (w 0xa2c3e68b41093e 0x23b20fdc1fb0b8e 0x28d42e3843f11d2 0xa2e0fd8a4310ee) (w 0xf121c5c62d0521 0x58c28543c59342 0x16a4109872f0336 0x143c43285610cf2)) (q (w 0xf1426d85cb056a 0x7ec023828b087e 0x66e48b8b6082c7 0x172c1b5850f0a0d) (w 0x150c21f819b0846 0x3c0fd845d0bc6 0x58e145804702c6 0x3a604c80f501d1)))) (q (q (q (w 0x58c14789310381 0x11c50b88ec8337 0x702109c1fb0b8e 0x28020e0c1631486) (w 0x58c0e082130d82 0x2b43a3419b8336 0x11c4cc81048383 0x58c43280010d5a)) (q (w 0x1d4a005c00b0336 0x268451a810591d2 0x2c02381fb087e 0x4861ba81208017) (w 0x28d43a988370ed5 0x209c0078b990806 0x2c2c785c70016 0x2c126800b003e))) (q (q (w 0x1d42005c0c710ee 0x110c0104163815a 0x66e4a987668043 0x1f643da846d0f85) (w 0xa24429800083f7 0x84e2ef89510efa 0x84c58e89131221 0x1f0422e810f009e)) (q (w 0x114c17d81fb0aa6 0x43e2ef8ae10d3a 0x154c3d9842b11d1 0x1a7422982fb03f6) (w 0x1d3a109c5df15c2 0x7ec2a98213021e 0x177c34e845305f6 0x8d4598410f95c2))))))) (q (q (q (q (q (q (w 0x12b425487d88427 0xfdc192832f0b82 0x17c42db8a5307ea 0x2894353424d8bbe) (w 0xa3e1f588050517 0xc6c3bf82d71031 0xb5434b82330512 0x2b842a984510d4e)) (q (w 0x260446f432f829a 0xcbc31b834b0a1e 0x534208828f16c2 0xcbe57085430bbe) (w 0x176c28789810561 0x2f1434b436b8d2e 0x2b8411a82931676 0x5342088636878b))) (q (q (w 0xb2c58e8b2105f6 0x2b842ef85390bb6 0xdae1e28af506d6 0x16bc17d82351641) (w 0xb2c1cc8451163a 0x2b842a185df0d2e 0x1bcc018410f821e 0x2e542f881fb04ce)) (q (w 0xdac21585df05f6 0x1df411c824c83f7 0x9cc1448b61065e 0x2e541478af503a2) (w 0x104410986a705aa 0x10ac08781fb029a 0x2b842a185df06d6 0x7ee1498828821f)))) (q (q (q (w 0x9361b684330845 0x1a7a147c06f0c95 0x13c58a42fb8472 0xbcc17a8009060a) (w 0x13541f984e885eb 0x25a197c1710882 0x9f416c82410172 0x35205cc74b0f1a)) (q (w 0x1f0a06ac411029a 0x9f6287852f16c6 0x8f415282c103c5 0x2b44978bc304ba) (w 0x22c42db436b8506 0xa0c1fb83f90496 0x55c152424b815a 0x78c125825702d2))) (q (q (w 0x112422382830412 0xfe419680ad07ee 0x1f1c3d780ad0d5e 0xcb41b54157808e) (w 0x112422386af02ae 0x1ebc05683f907ee 0x8420abc0470f8e 0x5a635787af088e)) (q (w 0x10e421a86ab0421 0xdbc096416982d2 0x19dc51a8b5c825b 0x92e3bb800b0122) (w 0x14aa1b5cbd90ef1 0xdbe0e1857d0afe 0x168207bc55501ed 0x16b21ccc5551492))))) (q (q (q (q (w 0x8c2db43c58ac2 0x1f2a011c32d0966 0x8d4597410b8216 0x103e034878c8807) (w 0x9e43bc82730d7a 0x11c3e382830e96 0x152453a87c08833 0x179c16b88c90f8a)) (q (w 0x11642b387cb0bc6 0x12e412885cc883b 0x2e41208ac084a3 0x2e63c680470f8e) (w 0x23dc47288df0205 0x1abc3e18053056a 0x116a081c4a1109e 0x10ac3e487af1532))) (q (q (w 0x1abc24d8499091a 0x1f2a184c30b0612 0xc2422c85670bce 0x1f0a184c21505ae) (w 0x1f1414fca67053e 0x10c60e187ca8617 0xe14101430b8616 0x246c11c890b1582)) (q (w 0x1de43e588a10412 0x166417282eb0756 0x1f2428f8bbf0b2a 0x1abc18487c50616) (w 0x89416b80470f8e 0x79c3534203860a 0x11143e485db0a12 0x16642cb850f0a3e)))) (q (q (q (w 0x1e320f3c2250f8a 0x1ccc17487c9154a 0x169c2d287630012 0x1f1c0f3823507c6) (w 0xf2c1828215008e 0x85405d87cb0406 0x2ee17980ba8407 0xf743e28697053d)) (q (w 0xd7426c421587c6 0x8e4131817909a6 0xb9e173868c853f 0x213411b829f0f81) (w 0x10ac48b429f8b16 0xfac3cf827d0bb6 0xe6c2ed427d8f5e 0x9f43e2430588a2))) (q (q (w 0x47213ec305053e 0x21cc47980f50716 0x95c4c88adf152e 0xadc34b83e90f8a) (w 0x8e4173878d04fa 0x1f1c10a89870ef2 0x2ec3e582d7008e 0xc1c22883a081eb)) (q (w 0x175a08ec2d70d2e 0x16c22885db0a6a 0x12640a58534842b 0x64c3bc427d8bb6) (w 0x3cc1df84d90766 0x1a9c0e286d90f1a 0x179c3e1845904fa 0x1f0410a858b14ce)))))) (q (q (q (q (q (w 0xb5c08e81c5909a 0x47607a80bb0f96 0xa2c34e885d16ad 0x3d408e87c50b5e) (w 0x2ec3e5820305ae 0x2b7c4f7809681eb 0x179417287790472 0x11ec2d7850f177e)) (q (w 0x3d43e4820305ae 0x25a08ec0bb0f96 0x15443bc823915be 0x2a6c3c685e505ca) (w 0x1f143e482d708f6 0x2ec07a87cb023a 0xedc1ee86de823b 0x1e342f282e7088a))) (q (q (w 0x1f2416b858b1536 0x47405d87cb01ea 0xf8c173840e8177 0x1f2408e80bb0f8a) (w 0x22410940bb81ea 0x22611a83e30b5e 0x3d60a6841d0931 0x1a9c22882d108a9)) (q (w 0x8942cc411d88a6 0x1a5c1a5831f0a1e 0x47407a83cb07ba 0x261c0a680890f8a) (w 0x1de43b1874b05da 0x9e414082830f92 0x1f1c05d82730832 0x62c03b4089808e)))) (q (q (q (w 0x2f41168009051a 0xb2c1ee87cb0f1a 0x199c18c8525042e 0x162c0448289029a) (w 0xc7422289d88177 0xe3c00481470a0e 0x162c04483dd0736 0x52c06e418b8796)) (q (w 0x37634b8525062e 0x8b40c782230361 0x63e14380dd00ba 0x63c2f9818b0f95) (w 0xa1c06e83e50082 0x17a05dc0bb0112 0xc6c3e1814b113e 0xb2c18281e7034a))) (q (q (w 0x1d8c26487cb01e6 0xf2c2c580890176 0xb2c0f38b088177 0x63e023808901e6) (w 0x1e3428386e90f85 0xc641cd838f0596 0x2240a6829301ba 0xf2c05d818f0ef2)) (q (w 0xc340c542038b16 0x2ec0c7822d0d2e 0xf2c0f3858b0796 0x111404a418b8b16) (w 0x176c29b818f8f86 0xc6c0a5848f00be 0x79e1e5858b060a 0x62c0f382cb0171))))) (q (q (q (q (w 0x22423d87cb0406 0x1de402387c704f2 0x1e3205dc1c30176 0x2ec3e481bb055e) (w 0x1b641db83788317 0xebc3e5405f80be 0x4540b482908377 0x242a0801882d3)) (q (w 0xedc36f401982d2 0x8242c5805b0032 0x153c2e682c30b96 0x6ec28f85930aa2) (w 0x62c3e58a9b0f1a 0x661e580bb0f92 0x6402f839b0cd9 0xf2c0c587cb031e))) (q (q (w 0x17bc3e540198b16 0xeb42fc837280b7 0x140428184ab0702 0x8440a9859280bf) (w 0x17c103860d0177 0x238453389090586 0x10c4222820913c6 0x162c35787c30a26)) (q (w 0x183414c80ba80bf 0x2ee35785e30bca 0x67435281570e95 0x246c3bc8083055a) (w 0x162c35781e304b6 0x55e15b80470f8e 0x5a60418acd0ec5 0x1bc3258acd1545)))) (q (q (q (w 0xe140b487791236 0x153c2a887c102ae 0x17342e580bb0a92 0x1e3428f80470f8e) (w 0x17a037c0891536 0xb0c455405f83f2 0x55c104806e82af 0x1de202fc05f0f96)) (q (w 0x9cc14382930172 0x17c0a187c880df 0x12e426187ae8173 0x128428888f904ae) (w 0xef410a41578f86 0xadc15c82bb0752 0x11140ab80950bc6 0x1abc06e837d0862))) (q (q (w 0x17c3e4858b0112 0x1e3411d80b90f86 0x25423d806e812b 0x1f0c248808900b6) (w 0x273407a405b8172 0x1d8c3a5814d023a 0x9e414082830ef2 0x1f2400c80470f8e)) (q (w 0x16e02d809580be 0x574415820706fd 0x178c0b58173038a 0x111404a84b911f2) (w 0x70c3e584a10a22 0x1f0c02d829d0596 0x6402f87c90172 0x2d5c34e40198b16)))))))) (q (q (q (q (q (q (q (w 0x2c2a02dc28b0bb6 0xfa4399834b0b4e 0x1a742d289d680bf 0x16ba04ac05b00be) (w 0xfa429c84990622 0x25604a869708a2 0x16bc11a8a710ec5 0x1a5c3c683e90a72)) (q (w 0x11c3e382b70596 0x1d8a05cc0190f8a 0x128418d82350562 0x14bc34e87c30296) (w 0x22414585db0a1e 0x3d605c80190f8a 0x17c24585a50635 0x1f1404a80b901ea))) (q (q (w 0xed202fc0890032 0x9744bf84bb07e6 0xdf40b887010dde 0x2a943c682c70b9a) (w 0x16bc11a87630b9e 0x11c3e3847b0d5e 0x1f1402f87c90832 0x1bb205cc2b70032)) (q (w 0xadc05c850f00be 0xfa4163840e8173 0x1f2400c87c50172 0xffc3e140b980be) (w 0x1a453d878d01eb 0x1f2404483390ec6 0x2e400c87c500be 0x1e3405c83fe8033)))) (q (q (q (w 0x17c3e4808900d2 0x2e608187c28113 0x11ec00c879f0112 0x12ba00cc05f0f92) (w 0x178c2f281270416 0x131c262833f0216 0x150c23d80690f1a 0x1f043e184a70032)) (q (w 0x17e00c85690ac6 0x127c2ae855b095d 0x2e2044c5e5024e 0x178c04487c10ac2) (w 0x150c23d805f0f96 0x202c1a5405f8032 0x10ac48b87ae8113 0x23ec1d287628173))) (q (q (w 0xadc16583e90f1a 0x1f2405c85db0696 0xbbc049410380be 0xa0c3bc87630e96) (w 0x15b408182790502 0x40e00c80470f8e 0x4744c38af70111 0x1d8c3a58093029a)) (q (w 0x9e414082830ef2 0x222049c0470f8e 0xf1c05c85db060e 0x17c3e48019130e) (w 0xc1c05c85da82af 0x1d2a05cc05f0f92 0x10ac08e87af147a 0x7bc09c8300823b))))) (q (q (q (q (w 0x55c05c80890606 0xd2c11a80190442 0x1f2408e85db0596 0x83412b40b980be) (w 0x1e3405c823b1192 0x4742ed82b70596 0x17e02f87c90126 0x1d8c0b888350f5d)) (q (w 0x40c3e0849f00be 0x1d2c475877880bf 0x642a188e9125a 0x16cc26e87c1093e) (w 0x1a9c3d782d10466 0x9c43b183eb0856 0x1eba049c05f0f3e 0xb2c3a5878d0da6))) (q (q (w 0x24c2ed8993056e 0x1e7c138876307d6 0x21ec249409380be 0x642a1840d0216) (w 0x1e3402f879f07d6 0x24e04987c900d2 0x2e63d788e90e95 0x18cc22c85e30f95)) (q (w 0x642a188c30836 0x2e402f879f07d6 0x252402fc0930856 0x4e41e380088127) (w 0x52c18d84990442 0x14e434e869708a6 0x62081c59d0b3e 0x15c42b3410b916a)))) (q (q (q (w 0x6422c810b0f96 0x17345a184b88217 0x51c1e6856d1302 0x10ac085849916ae) (w 0x167408187c90126 0x17e00c805f0a1e 0x8242e682c30175 0x1f1400c85430b96)) (q (w 0xb5c533409380be 0x1a9c29a81f70f86 0x2ee02f87c508a6 0x150c05d872b0931) (w 0x1f2402f87c50032 0x40205dc50f0126 0x29bc0938201051e 0x242453382670b2a))) (q (q (w 0x52c29a87c3034a 0x1f1400c85430176 0x143c04987c900be 0x179411289428177) (w 0xb2c1e5806f0b2e 0x150c23d85db0932 0x2ec02f87c50032 0xb44118896e80df)) (q (w 0x642a1806f0d4e 0x1bc0d580f280df 0x2e2037c0bb00be 0x2e6037814d0856) (w 0x1e3411d8ad10f5d 0x2e42ed82b70596 0x1f1c037814d0e96 0x24a037c0bb008e)))))) (q (q (q (q (q (w 0x1f1403787c90a3e 0xdbc3e5406f80be 0x2d3454f409380de 0x13fc2ca83a70a9a) (w 0xbf40d2851111f2 0x2e40fc87c28173 0x1f2c00c8543140a 0x1f1404987c100de)) (q (w 0x129c05c406f80be 0x15fc2bd87c10f86 0x1f1400c85430ace 0x1ba02fc06f00be) (w 0x17c3e58019136a 0x2f0c24189ce8033 0x17e380817103c6 0xfba037c9510ef1))) (q (q (w 0xf5c2f140938a3e 0xccc3d740b98f86 0x9e40a80268177 0x9e01389850509) (w 0x2212049c0190125 0x9c3e2410b85be 0x25a43b1411d8126 0x34c1a880351126)) (q (w 0x12141ec86c10e96 0x179c3bc82d70246 0x118c4f6893b0ce2 0x295c380859b0422) (w 0x4743e589f500a2 0x10643df86af0126 0x1e32049c40f0032 0x47624f80d39406)))) (q (q (q (w 0xd6c02b844b01cd 0x255c0b8817307ea 0xccc24f83d5106a 0x1b24488898881cf) (w 0x1f2408e80190596 0xb2c1ff40938126 0x2e04473832a8247 0x5fc0c0891308c6)) (q (w 0xe8c11c827904c6 0xb9417387cb0ef2 0x1ebc04982d705d6 0x643df86af023a) (w 0x1862049c0470f8e 0xffc16b82e70c36 0x1f1c11c8279023b 0xb2c04987c1008e))) (q (q (w 0x57617283fe82af 0x5a616581570ef2 0x64c30c898714e9 0xe7c4b2879e82ff) (w 0xecc560833b068e 0x55c231878d05b2 0x13d400c87bf0f96 0x60611c80930f82)) (q (w 0x1de43c6817f03b1 0x25b43e5818102d2 0x116404987c10032 0x204c444891882d3) (w 0x99c5c0851c8303 0x5c425d84cd0de6 0x20c069418b8942 0x1abc250818b0ec6))))) (q (q (q (q (w 0x24c3e080190f7e 0x34c491877881a7 0x34e3e187af0942 0x1f120b4c7af02d2) (w 0x35a0c5c4450196 0x26c40c540d782b2 0x5fc14381930f86 0x24c3e080190f7e)) (q (w 0x1d8c07d874a82b3 0x9e414082830ef2 0x3ee02387c704e6 0x2884020416982d2) (w 0x1e7c2f3815905ae 0x24c3e08287059a 0x1f1448480f482b3 0x43c682e50596))) (q (q (w 0x6040b487cb02b2 0x3d600c80930f82 0x8fc1fb89f7065d 0x162c3d7820d02a2) (w 0x43c686c101ea 0x1efc35781590ec6 0x1f2c0b485c70032 0x1f1c04987c10302)) (q (w 0x55c06940f5808e 0x3d43bc89510f1a 0x6043e5816901f6 0x1212069c0930f82) (w 0x178a07ac3570b62 0x34c23987cb02d2 0x47207dc0930f82 0x9e44a8878d0596)))) (q (q (q (w 0x11140bf87790472 0x5a402387c701f6 0x1f0406984730f96 0x76a07dc58b0126) (w 0x1f2c2c580f30596 0x1f0407d80d308e6 0x20b403b411d8126 0x47423c83c70782)) (q (w 0x1d8c07981a50f86 0x1f2c00c858b01f6 0x24c3e080d308e6 0x1e34174812281e7) (w 0x15141e080010e46 0x642b08a65148e 0x24c3e080d308e6 0x271207dc0f30f8a))) (q (q (w 0x4158878d0a1e 0x34c23980190ec6 0x1e3208ec0930f82 0xc74165828700de) (w 0x4bc08e82351472 0x11cc3e581690272 0x1be04987c101a6 0x47611a84df0dcd)) (q (w 0xf8425d80bb0f3d 0x1d8c0b882b10a1e 0x1bc23c856d023a 0x1f1407d87c30942) (w 0x34c239801901e6 0x1bfa037c0930f82 0x34c239806f0102 0x1be04987c10032))))))) (q (q (q (q (w 0x2ee04984730f81 0x1d2c53d805f0abd 0x1de404186c10ec6 0x844343829113da) (w 0x295c4fa878d044e 0x178c10780690e02 0x1f1c3df86af0bce 0x11c00c806f0f92)) (q (w 0xe8c069c0930f82 0x6405d87cb08f2 0xb1c1ff40f388b2 0x1f1411a84df0a62) (w 0x34c0f1854f0172 0x295c38089f50bc6 0x24c3e087bf0d5e 0x3cc09c811508b2))) (q (q (w 0x1f2400c80690f1a 0x11dc3e540b980de 0x2e607987630172 0xb8c22782b707fd) (w 0x1c044fa82270ca6 0x1f2c52b85e7149a 0x29ec0b887c30176 0x1abc034878d0172)) (q (w 0x1f2420c87bf0f8e 0x1164023801900de 0x2e60798139022a 0x9d205dc1d70bc5) (w 0x643df87cb1596 0x3ce17589ba81a7 0xd5c108844308fd 0x1efc4fa86af01a6)))) (q (q (q (w 0x1f243e5839d0412 0xe2069c01900de 0x182c31d8a1d00be 0x20c10d85910ec6) (w 0x1de454984851146 0xe7406989ed1276 0x1a43c686af0bc6 0x8243df89f50f96)) (q (w 0x1f1c20c80930f82 0x1bc3e480470032 0x1d8c02f874a81a7 0x2a0c3bc80830d82) (w 0x1e3435782110522 0x82456589f500d2 0x1bc3e480470f8e 0x34c3df87cb08c6))) (w 0x149c04987c10032 0x1bc3e480190f7e 0x8f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010489403),(3,1274554980711415812),(4,13825851550),(5,16711131221),(6,17114800363),(7,17047691390),(8,2804229382568962916361),(12,1843290),(13,16711745688),(14,72846340934455337304850592),(15,136904701649097),(16,68726658179149),(17,14647097638430552924164),(18,1252017190694215698),(19,2089201),(20,1085491220020011161),(21,1139543211977023657),(22,136903023509662),(23,104465954169001),(24,3579082728197568348164),(27,145138219417609),(28,145140366901257),(29,8389304397),(31,11275534473),(32,13423018121),(33,8389484589),(34,70126220784692042401128584),(35,17046577242),(36,139104396075128),(38,1842014031989407748),(39,15906611389),(40,69825901371471),(41,15704498285),(42,8855491099960185708638),(43,36574175498446683272060932),(44,16913244333),(45,76473450493249244576219324),(48,1085498367919333545),(49,15772115115),(50,17114734775),(51,8855473106448706035808),(52,1024059),(53,13503521126143666995231),(54,571989592027619366),(55,2072666),(56,8633895943756363407414),(57,113262516822174),(58,17114710203),(59,162),(60,131957099544612),(61,1080992561953177711),(63,126457260597407),(65,127006143865001),(66,68725986992201),(67,1085478022457639065),(68,76473450484242045321576608),(69,1085491218744803481),(70,127558852616361),(71,4685981954812540526665),(72,16711950460),(73,843866),(74,9335137999664214425790),(75,4685905389768638054430),(77,68725584338948),(78,4685738737890257813528),(80,8892186427520883359801),(82,16980582641),(84,562980743102570521),(85,68725181227033),(88,72846340934455336969306265),(89,15503794345),(92,1826906),(93,38388006940721396435894276),(94,131952670662715),(95,92367097372712),(98,1076489519061459095),(99,2040008),(101,508967238213836873),(102,12550742100),(103,16913473660),(106,140202833838233),(107,400218920854903678837517294263458528026647),(110,9335065923376129704105),(111,72846340961476386118508697),(113,6936818014670608367707),(114,68008866511834724789567636),(115,36574175471427284531486724),(116,1270046982769172501),(117,139653010751614),(121,1148547113099706555),(122,18777313066949189590320196904626094084),(123,4686035998008270356504),(124,69822746910767),(128,11216192416093779099688),(129,1139543212916842721),(130,1080947480969576533),(131,16711876777),(133,69825901027375),(134,9298226478424239046832),(135,9335106470063943704687),(139,252231819058225183),(141,56631426072623),(144,449219581772653416516420346535970867478549),(146,100063678988345),(148,123156108107928),(149,8633832914803466346551),(150,10323059699548191333689622245494264494947119153156),(152,382843903960907794),(153,1004406083547381919),(155,140204444180663),(157,102265856090152),(159,139104060407995),(160,7248076835),(161,16980467937),(167,1008910231185637528),(168,66523809259540),(169,1765463286167887918),(174,129205234262199),(176,1400997),(177,1053925882802642965),(178,1008916274136915993),(182,7869763114865550506888222761746436),(186,46734613487624),(187,11544101029),(190,56628540153864),(191,129208119910569),(192,17114652894),(193,10846928735012546469922),(194,1324112719359836199),(195,10847144912193109418018),(200,7181099043),(202,1008916277895102549),(204,139104396075195),(205,8634112146777865699368),(206,131953275003048),(207,574473698879455158262861996185),(210,7584178217),(211,12282306713),(214,139103993340091),(215,8597029516245009211552),(217,8154433772461833633928),(223,62129789599789),(224,900803494062653461),(227,77078356133926475786576055),(228,15503532199),(229,1080992560879296596),(230,1080992568865783910),(233,1148514673345421465),(236,123156577640507),(239,8855473085561676226654),(241,1747438439814627332),(244,16913268829),(245,8855513644349353476263),(246,8855283933276875825312),(248,139100771778743),(249,112162870960277),(252,17114685665),(253,846773498311581849),(254,1080961229026328744),(258,1342104577746755623),(260,8389533741),(264,1769956437951479812),(268,100067035119783),(269,1783467236833591300),(270,1035932929870848162),(275,1823999633479925764),(276,1369155862660497452),(277,1369155862660481064),(279,1805985234970443780),(283,1080978823360118984),(289,8389353501),(290,1144046262788374758),(291,483363),(293,16711598134),(294,481936843282751565),(296,68726725296185),(301,213860246470686),(306,69826572542026),(307,876589),(308,876599),(309,1148550411634614431),(310,217708537167902),(311,104465886920857),(312,1085497267669508265),(317,819747501359702073),(319,139104396075212),(322,17114587310),(325,9335137999664214417616),(327,167680758104094),(328,215509513912350),(330,900812294652076072),(331,1139547610023534774),(337,3468402267055121195059),(338,1751936541212688388),(339,8855491099959246184554),(340,1080966176425631856),(341,1787965338231652356),(344,7248560169),(345,103366643761308),(346,15704498268),(351,1769950939722170372),(355,13691756731),(356,2251540603391880423469506143387666),(358,127007083389097),(359,1144040760464621676),(362,9335137992517120098464),(365,69826572410959),(371,13825990843),(378,9408924966612062691517),(379,16711950489),(380,131405465510039),(381,30790016950294),(382,7584145453),(383,17114685623),(391,1080925489730379801),(393,132506654941367),(400,855785096552456355),(402,4631060530),(405,1967604204936641326886743726850052),(411,11953868503918762827842),(416,1468216364308684866),(417,1468229558850871362),(421,139104060408012),(423,14462819373070820950046),(431,8560329705424172949700),(434,1085471975143637145),(435,8892344063958369771673),(437,9371981917421889658934),(439,17114652897),(443,21104029974469334850386011432547450884),(447,2576101250941131395784070798860322),(449,53332622811205),(451,16711753911),(452,1135033558256959558),(456,8892371098750474960950),(458,130857655976106),(459,1013428677173092512),(460,38386973855480580177051694),(462,8523595823),(464,8302025739447267483710),(474,237712598388891330329757057028),(476,29017208394613598349279262),(477,76775645036649803500224571),(478,314460346836157933512206548996),(479,13691871431),(482,72846488553457669969150128),(487,508960090381574223),(493,12396716473473078771788),(499,1765480878152605755),(502,1008927826593300680),(504,1810629),(509,1967604204936641326884544569311236),(510,139104932552887),(512,1139542659469017139),(513,8892344056810604667033),(514,1144045712696983711),(515,1139531664621060132),(523,8302034753246813823129),(524,8389345337),(527,1382810917751375450865148953783548316934619140),(528,216060678782980),(531,140203505017057),(541,9372081028507380973679),(551,66524480462884),(564,5704810521),(566,572013784035188821),(568,314470623812604961912907325470),(570,22972025741072761161400324),(574,65289410679062857581273236),(577,213861655527428),(580,1080992568462647392),(586,6577365060),(600,152462619176768968098183432978306431131652),(606,486445390309326866),(607,14315182349742510407684),(609,46733874995221),(612,17114710199),(613,1040442027190706345),(614,46733002571795),(615,130857454854302),(619,307042983687591149205452980228),(625,92367366217818),(632,14499649805324959522820),(636,14647093138680357363778),(637,66524413272105),(638,307042075775525145591914201092),(642,60480320782378),(653,1148544363850547296),(654,25692219515670119061798916),(660,8855491124145750286427),(664,8892389116999288594608),(665,1085498367852109997),(666,139104127639708),(669,1148521271354851497),(670,1139542662825377980),(671,6577365069),(672,138554573168797),(677,132507192090782),(678,62129655570479),(682,69825498677279),(685,69825901379663),(686,8523669551),(691,140202833862830),(694,132507192058014),(695,486445390779555868),(700,17114685647),(704,1747458785141817348),(705,131405465313438),(707,76775645036654204835709094),(708,628946386445522133719029514414),(717,314474552710730131132458958852),(720,2877975834164675854366),(732,1139542662825377853),(734,1013419879603437721),(736,25692477869171840758489092),(737,164382223220766),(738,23576488659887275137712132),(745,136351657033785),(750,307042076919223278161906401284),(756,572019281593229374),(758,1117021362663014457),(762,846777347005030560),(763,32039412254177979615526942),(765,1040455222470893721),(766,122608902725799),(767,67708000215087108511219864),(768,23576045938032805247467550),(769,38387527208270343327563806),(770,1139541013624758459),(772,113261375856791),(773,3252489),(775,1085496718316200105),(776,145690525548574),(777,1013414382380908703),(778,1751937640858533892),(779,3186987),(784,3219787),(789,5704851481),(790,3219739),(795,8892344074404938490016),(797,3252519),(799,3219805),(812,12483739699),(816,3252551),(818,3187019),(821,8892402629447505420493),(826,68725584338964),(829,91882494613610099357548552),(830,1071985916615409820),(834,8560194570494699405465),(837,843835),(841,139100771770522),(842,1013431976446263449),(843,16980213949),(846,139104396091548),(851,139103322218668),(854,16711630906),(856,12483739746),(858,1058448727709048926),(860,4899495972),(864,12550856857),(871,17114685615),(872,136904701452471),(874,68726389317673),(877,69825901322319),(885,8389451853),(889,35),(891,13423149193),(896,1024045),(898,1085496718383702214),(903,102265856147493),(911,104465886994601),(915,8892389113150460780705),(1021,68726725288021),(1023,123158724870213),(1024,69826370822199),(1025,1144006672785358916),(1028,1085497268139327657),(1030,123153825914964),(1037,9999974485),(1038,1008889885857849365),(1039,1139541563380416668),(1042,1080995317913796767),(1043,17114800353),(1045,62129789820970),(1049,6174711837),(1050,53881774612516),(1051,46732935503897),(1054,30789547139077),(1057,3758505989),(1059,837761897251823674),(1060,1884165),(1062,69826572509246),(1065,1085470876638716064),(1066,69825498669118),(1067,30790016860180),(1068,12214804485),(1069,16712007881),(1071,696325),(1072,5),(1075,16711999657),(1076,140201558532199),(1077,7600900822769125843102),(1079,17114603710),(1080,1058449279075770522),(1081,8523472958),(1082,1040455223880523926),(1083,16712081609),(1084,15435726907),(1086,8523489359),(1087,1080987620124197023),(1089,1144016572147990591),(1094,1071984270166646953),(1096,69826572509222),(1097,6912786470),(1098,7382818886),(1100,9335137996364337193136),(1102,69826572509278),(1104,8389533788),(1105,508960090515644448),(1106,138554573144173),(1107,139104395993275),(1109,8389533756),(1110,71939646596686239668559922),(1112,3652874208093711826994),(1115,132506722296015),(1116,8302007703607811686536),(1117,16040058942),(1120,1085471976418902185),(1121,1085491220154228889),(1122,17114579127),(1123,9408924972659309617328),(1124,1085491218006483097),(1126,1085498367919579305),(1127,876594),(1129,1468216364308684869),(1130,104465886945446),(1132,70126220762173494508462216),(1133,12684927138),(1134,2089191),(1137,69826572066863),(1139,56628607336493),(1140,6174711833),(1142,9372081028507381202968),(1146,32439351353369),(1148,7584178244),(1149,1085497268072218793),(1150,1085498367919587497),(1151,69826169856038),(1154,508967238280945737),(1155,7248633892),(1156,69826572542046),(1158,130857387475127),(1160,995399983871516829),(1161,12818833502),(1162,103907607330852),(1163,6174711881),(1164,140202632396974),(1165,69827108986911),(1168,32989107265556),(1169,802871),(1170,7248314409),(1172,459413345372913704),(1173,508960090515800137),(1175,382836758007808025),(1177,6577225763),(1178,7248601129),(1182,37387153735700),(1184,8892393607401084805182),(1187,8892267489015909703772),(1189,4464440851153048338457),(1190,14832083004),(1192,69825297080375),(1195,7248601156),(1196,7584178212),(1199,843826),(1200,140203907670238),(1208,6107603021),(1210,1085497266528575663),(1211,62128984006692),(1213,32989308715044),(1215,68723235127325),(1216,15705358435),(1217,12282282143),(1219,13825990839),(1220,16980345019),(1221,54429852565540),(1223,127007418933398),(1226,7010587002960048496790),(1227,7382818854),(1229,5704810525),(1230,436900847076155469),(1232,68727060832347),(1233,138554573062228),(1234,122604070248551),(1235,53880298070055),(1236,4464440855001540362265),(1239,69826371133531),(1246,130857454854215),(1247,855787295844130979),(1248,128650444644436),(1249,139103322218685),(1250,16980476091),(1252,17114800311),(1253,843831),(1254,100617059377312),(1256,7181492283),(1258,130857387499689),(1263,1085498367650930864),(1266,68726725238869),(1268,15435849812),(1269,69825498406943),(1270,69825498374175),(1274,8389402653),(1275,6510256205),(1276,92366560911444),(1277,88517196349520),(1281,802875),(1284,7181205540),(1288,1008921229187940551),(1289,571989592027619350),(1290,53332421550100),(1291,53332421550105),(1292,121502343847962),(1295,46732935462937),(1297,7181197362),(1299,1080992564704575596),(1304,572019281995718711),(1305,53332421550153),(1306,2039961),(1309,46733204062237),(1311,382846104259338260),(1312,68725584339012),(1313,16711999689),(1314,59379332751396),(1317,6174711827),(1318,571987942156083236),(1319,136355146301539),(1320,62129588314185),(1322,5704851476),(1323,8389402701),(1325,9372026982012914884704),(1329,130857387499686),(1330,132506923622601),(1331,69826572542014),(1333,46733808050213),(1334,1144046262451945540),(1335,62129655504975),(1341,8389484585),(1342,1080990362929848404),(1345,69826572116015),(1347,382838407677943833),(1348,1144014369366941753),(1351,15101321390),(1354,68725181620297),(1355,69826572148783),(1356,8389304349),(1359,1486237360290619461),(1364,8560118009301235474568),(1369,1013414382112473241),(1370,9372063014105919062136),(1372,1144028117624897718),(1373,54431530131476),(1374,46732599926804),(1375,68725651447858),(1377,1144046259231064148),(1378,1144037463138041982),(1379,8389492795),(1380,17114603703),(1381,69826572460111),(1382,8389238825),(1383,14831755284),(1384,544982288182951961),(1386,7181492279),(1388,139100973129898),(1391,571987942693027871),(1392,1080992568865448047),(1396,9298239977124264730678),(1397,138549740404773),(1398,100065759666233),(1399,819747498742341686),(1401,1080992568865448030),(1404,11274977317),(1407,138554169589859),(1408,1085470876840091808),(1409,128654135623748),(1410,1008906380478488630),(1416,123709957996697),(1419,1080992568865447998),(1421,900819989152989241),(1423,1085491220154384585),(1424,92367500353595),(1430,1144037463138041952),(1431,1013413282600845465),(1432,1013413282063917209),(1434,46733808001061),(1436,123157785346099),(1437,76473450412164107768037529),(1438,1135039056016367700),(1439,1058448727910678691),(1442,68726725296165),(1444,837753101695270969),(1449,9372085504062481956884),(1453,7010609525906256240800),(1457,59380809244745),(1458,139651399532613),(1464,1144024264971354197),(1467,7379535391383689535546),(1468,1144052859925217364),(1469,72846488539942471228522672),(1472,6510256157),(1477,1080992565644075062),(1478,9298059825444266410069),(1481,122609372487854),(1482,1144042963648503892),(1486,15906152610),(1489,1080992561953103956),(1491,8633977015148269445156),(1492,1044962120968954014),(1494,900812290155651109),(1496,1135043461243666541),(1497,1053965469382221920),(1498,8855446071660761366586),(1499,1117002666804420677),(1500,1080963974248136761),(1502,136352864600133),(1504,1024107),(1505,66522869604371),(1510,1135017065582338117),(1511,1135017063367745556),(1515,572019281996030043),(1516,76775275867520120086290486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2194715 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c02fc0630a11 0x11c3e285610b96 0x1f24034878d01e6 0x24c3e080b900de) (w 0x11e037801903d2 0x1ae231806b0bc5 0x2ee05d84610521 0x34e3bc808309c5)) (q (w 0x1a43c680bb13da 0x1f0c01080430422 0x1f0402389f50d5e 0x1efc03787c90126) (w 0x3e406940198032 0x1f04034878d0032 0x11c3e184190126 0x2d1200cc06f0f92))) (q (q (w 0x1f1428980790942 0x1f0c00c87cb12c2 0x1bc3e480b9008e 0xaaa00cc0930f82) (w 0xc1644021847e 0xe4398241013a 0x54412a80ff0b01 0x11d2021c1710562)) (q (w 0x1fca023c37106da 0x1ab43cb406f801e 0x1b4443b8b7880f3 0x1b0400d80cf0016) (w 0x2de200dc13707fa 0x2622049c0cf0016 0x181429a88710212 0x1d204ec077138a)))) (q (q (q (w 0x1ad403b40b98ae6 0x1ecc05c800f101a 0x27604e80cf0016 0x2e610c83bf0a19) (w 0x6c12589cb0139 0x1d2401a817c813b 0x92c43b82f70f3a 0x3c59e87610036)) (q (w 0x24400581ad104e 0x2e4269400f813a 0x158426d866b09a2 0x150433e82b28173) (w 0x1ecc05c81ad0a12 0x244005801b001e 0x184a031c063013a 0x6742e682b705ce))) (q (q (w 0x6c05c87b70a3e 0x18c2bb8575005a 0x244005800f0f66 0x8dc24c40bb813a) (w 0x7f400f805d00b2 0xb9c0a381330636 0x147c0d685cd056e 0x2c00d80b90f6e)) (q (w 0x2ec016809d0122 0x1ecc03185750aee 0x274048800b001e 0x274048800b019a) (w 0x1ed40d287b6801f 0x6e0668761001e 0x33c0078a7b0f69 0x3343b0801b014a))))) (q (q (q (q (w 0x3c165853c8037 0x2c06780a50122 0x170c0de400f8036 0x7e0d781ec8037) (w 0x24c08382970001 0x290c209800f0d5a 0x732016c877070e 0x3c356824112be)) (q (w 0x139c00684e109da 0x92a016c02d10b6 0x92a016c02d070e 0x16e412b40599392) (w 0x33c05281c104ee 0x3c35680590482 0x2c0488a350e8e 0x36006802d0f3a))) (q (q (w 0x24400688670001 0x1ab4016879d0016 0x1a2c3d1400b801e 0x3c356802d0016) (w 0x2c1a680c68017 0x1eec5e688f88017 0x13ca006c7e70fda 0x2c277400f8016)) (q (w 0x16600587dc805b 0x1ee202ec00b0ea9 0x2c3d440638016 0x24e00587f08123) (w 0x1e0a04ec00b0fd5 0x2c14d40a58016 0x2ee00587e48173 0x1f4a063c00b0d85)))) (q (q (q (w 0x2c3b640cf8016 0x3ce0058ab481a7 0x2eda07dc00b1761 0x2c5de41078016) (w 0x4560058a4e8213 0x17b208ec00b0ba5 0x30c4ca400b8016 0x15b426f888c8247)) (q (w 0x2fe05f80d2825f 0x18a099ca8900dd 0x2c6c0484125824a 0x55e5a48078826f) (w 0xe420acc859018d 0x87c0f541698626 0x62e176871e82fb 0x37a0c7c0170a39))) (q (q (w 0x4c2e040df89ca 0x44e08989108327 0x5b207cc27901f1 0x16d4458416d907a) (w 0x406080822a833b 0xa4c18f811101b5 0x9cc5598aec81b7 0x474179822d0223)) (q (w 0x2bb4464811c8357 0x6be4e087b6835b 0x6ee05d84a11405 0x10b448b83130121) (w 0x70622e8018837b 0x23ec2ed856b07d9 0x1e20e1c2cb119a 0x3ec0dd850f138a)))))) (q (q (q (q (q (w 0x6e103801a81f7 0x9ba0ddc32707e9 0x231417884c902fa 0x71613b805c82fb) (w 0x73634b84510ba9 0x7ea05fc281017d 0x75e29c869d0d2e 0x3820edc2351012)) (q (w 0x12040f3c13d1036 0x2bb413981e683d3 0xcb41a0889483cf 0x13425d858d0cc6) (w 0xfdc05782530ade 0x79c24383a907a6 0x1a8c13982fd03d2 0x105408e803d069a))) (q (q (w 0x21a0f3c49f15da 0x6b446183670bfa 0x126a0f4caed023a 0x1cc11681b706ba) (w 0x4d41a284090012 0x106c139814d1172 0x105a0f5c11d007a 0x6ce20d803d0366)) (q (w 0x6dc0d881f3003d 0x241168073003f 0x47413983e507be 0x8b41cb801e8363) (w 0x6cc2358a8f00e6 0x4d40f581b106c2 0xf40a680e11172 0x7e20d8273023a)))) (q (q (q (w 0x2ba4039c6a70939 0x106c0a6831d0462 0x6ac2b3869481c3 0x2cc3be413595da) (w 0x9cc09a813301c2 0x7a400f811d0836 0x8b418e40e195da 0x53413980c10012)) (q (w 0x47401e841b1172 0x3841ef81e9003e 0x105423e401f814a 0x492060c11d04e6) (w 0x64060809f142a 0x1df2060c01f0ef6 0x120422c81e70302 0x38600c80a5085a))) (q (q (w 0x5ac0b9854d0259 0x1dda096c95912ae 0x2ee400f877b01c2 0x29457680c1027a) (w 0x57c5ce88fc8183 0x74c46381b90b06 0x30411a84eb010e 0x2bb408e803d04e6)) (q (w 0x5142b640c1814a 0x230418f8061043a 0x8d427581b902be 0x1dca070c087007a) (w 0x15ac06f413580d2 0x13ac11a821f033e 0x2e7407040df810e 0x8d40dc815f11b6))))) (q (q (q (q (w 0x9cc2758087007a 0x38608e80a515da 0x1dec070836b1771 0x3040528aed003e) (w 0x1e1200fc11d0166 0x150c40f40c19156 0xf544ac800b0b2e 0x2945dc801f026e)) (q (w 0x25640a1800a81c3 0x59c0b080e10ef6 0xb4c03b818d036a 0x89411a8bb90182) (w 0x29408e8273008a 0x50c2c34045856e 0x1dc08e818d06de 0x2945dc82b70182))) (q (q (w 0x36c34b845681c3 0x2c4420883e9092e 0x22ec2d540db846a 0x5d4092415f809e) (w 0x57c24c83cb02cf 0x2413581390266 0x6b411a801d05ae 0x4dc052811d01c2)) (q (w 0x3860228033003e 0x44403e80811751 0x29408e80e1045a 0xd6c199877680fb) (w 0x2940198bb907aa 0x4ca040c01f026e 0x277c2a185690bca 0x1e12070c11d046a)))) (q (q (q (w 0x2dec34b850f0b9a 0x8d415b801f01c2 0x2041b282d7023a 0x2bb408e807d0ef6) (w 0x43203ec045014a 0x15b446689df0d3a 0xc1c188877b0102 0x1f40a681450292)) (q (w 0x2bb408e8273008a 0x2c142e74045814a 0x1f63c282b708f6 0x53400e82e70269) (w 0x1e1403e877b0142 0x47411a80a515da 0x2aa40198166803b 0x740ed82d10796))) (q (q (w 0x2bb408e8273046a 0x7600f8137014a 0x35424b89a50265 0x294576814d0822) (w 0x1dec07387768067 0x4dc05286a30066 0x492019c77d003e 0xcc4e1877b01ce)) (q (w 0x7c09b86a3014a 0x745dc80c10efa 0x7615b80a5008a 0x442022c2b70181) (w 0x2422c822d1226 0x1cc43f849707ba 0x53400f811d0822 0xdbc09980a515da))))))) (q (q (q (q (q (q (w 0x11434b82d11386 0x7400f858b005a 0xd641928342808b 0x181c330803706b6) (w 0x27ac54b825b04da 0x1dcc46e81331596 0xf5406082cb0cb2 0xb426080450ef6)) (q (w 0xa0c08e81a10b16 0xadc00f8137014a 0x28cc092402d803a 0x11600f81370032) (w 0x21a41f182f50931 0x2bb40a681ab0ace 0x25d45c9808880e7 0x1a744e183e91572))) (q (q (w 0x1f634b82d30596 0x244c22c8411092d 0x1f43c2894d029a 0x2840a680730266) (w 0x137c3be80450ef6 0xadc00e802d0f02 0x760528aed023a 0x9cc00e88530239)) (q (w 0x1e144a385e4805b 0x11434e8940808b 0x10ac08e823505ae 0x23040528aed0292) (w 0xb409e84870796 0x8d4597877b0856 0x2bb4139801d023a 0x10bc07b402d814a)))) (q (q (q (w 0x2cec3c2801908ba 0x8d4597877b005a 0x2bb4139801d023a 0x1e1a016c0a50506) (w 0x1dca016c02d004e 0xc6417580c1057a 0x171c4d0877b029a 0x2ee400e8aed04e6)) (q (w 0x11600c80a5005a 0x2cc411886a70065 0x74576811d06de 0x1e14052802d1772) (w 0x28cc3bb4033808a 0x4dc00c80330ef6 0xa3c0804033803e 0x17842cb81bf11c6))) (q (q (w 0x3d2022c46308c2 0x165c29185210aa2 0x46418a82250b32 0x24ac451813d01fa) (w 0x1842022c3d5008a 0xd6c2f280370aa2 0x179c23181250666 0xa0c08e81a10bd2)) (q (w 0x1dec1ea80330266 0x7c09b802d1772 0xb5c0224073814a 0x9cc3bd8073008b) (w 0xa0c351811d0342 0x4cc00e801f026e 0x2940168bb90066 0x84416185cc80e7))))) (q (q (q (q (w 0x147c080859907a2 0x21cc12d86450522 0x4740d085e50aa2 0x4dc3c287010d46) (w 0x2ee40198133003e 0x6200fc0a5005a 0xcc099801f08ce 0x7e01981330bce)) (q (w 0x143c2cc83cb0741 0x89411886a70bb6 0x7408e801f1662 0xb45dc80330266) (w 0x2945768073029a 0x7c16b8318803f 0x9cc00e8073029a 0x9e400ec0a515da))) (q (q (w 0x257c0598058803f 0xb600e801f0472 0x29ac5224033823a 0x1f6034807880e7) (w 0x143c092810900e5 0x1ce00f80330122 0x20600e8aed0389 0x13ac55481f50371)) (q (w 0x8d40eb4089807a 0x30608a82508143 0x38616c81c10bcd 0x1a9a073c0df00c1) (w 0x3d659885db0462 0x147c07bc9e50031 0x27b41a785e281fb 0x15441a741019506)))) (q (q (q (w 0x4461048092821b 0x2a0c2f181530bc9 0x4442e682c30422 0x147c04880c707a2) (w 0x7428f85930126 0x4cc00f8093013a 0x4660e484d28223 0x150c03d805f00f9)) (q (w 0x24c03981330222 0x1f4049405f803e 0x147c0604111803e 0x30600f8093013a) (w 0x33c482854300e9 0x3040fc8091013a 0x24c04e81110a3e 0x35202fc05f003e))) (q (q (w 0x20408e80f51386 0x245c048407580e6 0x49403a80cf085a 0x1d600c801f00be) (w 0x10f4162822f0c9d 0x23c00c40c18882 0x4cc00f809d0122 0x1d600f806300ea)) (q (w 0x1cc08e81cd01e9 0x17c03a80cf0102 0xb608e802d003e 0x15b417c846f01b5) (w 0x100c46488fd0162 0x1d626f8235029a 0x2e00e82690015 0xf12058c56d099d)))))) (q (q (q (q (q (w 0x1d438285311422 0x84206ac23509be 0x42c4f682910e02 0x33c0288a5713ea) (w 0x24c09980c7003a 0x2c06a80590092 0x204039802d0066 0x7600f8273023a)) (q (w 0xbe4237807f0815 0x1044464854b0aca 0xfa4163807c80ff 0x74201807f0b5e) (w 0x2c024809301aa 0x7c039808104e6 0xcc08e802d046a 0xdea005c02d004e))) (q (q (w 0x248c052401d8726 0xb64538078803f 0x20aa019c16307f1 0x8f4010401b8036) (w 0x29bc093801a8043 0x6e4848a670a8e 0x22b40c281a1001d 0x1132039c2630b6e)) (q (w 0x245c1ad899b07a2 0x2cd441a407d8666 0x99c00d407f8b6e 0x128c0c940818de6) (w 0x21f419a83b881ab 0x60a06dc59311f2 0xcd44ab40f582b6 0xa4412d82110b02)))) (q (q (q (w 0x4461a3890c8217 0x31608880c510e9 0x4440628577151d 0x47625087b4818b) (w 0x1dfc19984a10929 0x4960b487750eee 0x12e425b80f10261 0x64a099c50f0d3a)) (q (w 0x2b3c1fa81d1065a 0x20ca09ac42b0d4e 0x99c0f14137886e 0x141209cc13712e2) (w 0x23fc0238617040a 0x99c09b8139047e 0x11e2a985b70de6 0x63a09ec1a70e9d))) (q (q (w 0x8fc13384bb026e 0x5c425088cf047a 0x63c59a84ba828b 0x2a7c1324149847e) (w 0x5449e415391f2 0x1682009c0170026 0x16dc130820b0476 0x127c23184610bca)) (q (w 0x5bc25c40159122 0x11fc2aa8602802f 0xfdc074842482b7 0x128428c801681d3) (w 0xfe41278a08802f 0x1bcc2db823f031e 0x26ba0afc2670942 0x26720b3c7b1172a))))) (q (q (q (q (w 0xc8c2fb4169887a 0xfd4211839d0db6 0x11742aa847102d2 0x3a20b5c42d02d3) (w 0xfd419686f3000e 0x8641ca40079496 0x5be26884d30692 0x8fc5c584bd0ef9)) (q (w 0x1dfa0bac5b70472 0x9620c0c23902be 0x4b20c2c1931576 0x1edc35587b5035e) (w 0x63609b815e825b 0x6ae02c8ad50149 0x189c148802505f5 0x117c08b8480804b))) (q (q (w 0x6b642382a6822f 0xb6404b40bd817a 0x176a04bca9715be 0x6c628784b5122a) (w 0x1dac1658171080d 0x100411d82870f2a 0x2020d9c4a1119e 0x1ed40d784a11406)) (q (w 0x2062888080836b 0x176c3b4850f0561 0x2043c982cb0106 0x58a0dbc5b50476) (w 0x1da40f881510512 0x2f646782cd017a 0x233c20082890209 0x1edc3f181b30856)))) (q (q (q (w 0x1dc414381f0820b 0x1fbc50181a50f36 0x1e0413487e28367 0x294454180da8373) (w 0x1e4c3b985470a22 0x1c42a380da837f 0x1ca038c77f1716 0x90405a854310ea)) (q (w 0xb6450988010c76 0x6fc54b826d00e2 0x1c602a845908f6 0x108425f80230999) (w 0x16dc148825b04da 0x60448d8a830047 0x4dc3bf800b02b2 0x6416d89710102))) (q (q (w 0x1ce0dc81b5053a 0x246c04b82db00e1 0x1964467877f0f26 0x2c23d81b500e6) (w 0x3344fc40718372 0x78416240738f6a 0x171c05384cd04ae 0x26044918780812f)) (q (w 0x248c3bf40b580e2 0x260405a829d0102 0x1c44c086b100e2 0x2d4c56785d880e3) (w 0x2c53689070986 0x1fbc3f485110f7a 0x2d6082807180e2 0x81c0ea82a106fd)))))))) (q (q (q (q (q (q (q (w 0x242441588cf02aa 0x256447c826514ce 0x29543d240db8a8e 0x69c072410582c6) (w 0x27c0a682890186 0xce1998a550066 0x1bcc05e8135036d 0x644b880330f4a)) (q (w 0x24d2019c1b501b6 0x1d443b483f700ae 0xb9436088d502c6 0x280c4cb879302f2) (w 0x212457080db0fb2 0x2d40da80331302 0x6cc038403380e2 0xce01987e90942))) (q (q (w 0x1c625f80a70905 0xfe205ac33314aa 0x50c019407180e2 0x1f6c4e887948067) (w 0x261c06e40bd8fc6 0x36e14383df07ca 0xf22072c18b151d 0x3744c38345003a)) (q (w 0x91406d849308a2 0x760728287059a 0x59206dc3bb0f1d 0x23c3a340dd942e) (w 0x23e06e87530e9a 0x1ec4066888310a9 0xcc00c808f01bb 0x1d0c3158774811f)))) (q (q (q (w 0x28cc3c441658eee 0x24ba0c0c78f0f16 0x207411c81b3957a 0x6d6005877b0e9a) (w 0x3a42f1862d0219 0x10b422e855502d2 0x33400c8169836a 0x6de27a8033053a)) (q (w 0x77c2f1854313a9 0x6d60da87b0837f 0x6fe0da845d037d 0x1e543c885490029) (w 0x7164af87da802b 0x6dc04781bf0031 0x9340ad41b78066 0x11742168909073a))) (q (q (w 0xd3400c8169036a 0xcc14e80cd011e 0x1540e080da811f 0xcc0db808f00ab) (w 0x36e44185e6811f 0x1dec3c78a310f99 0x90416c80d682b7 0x35e518806d1426)) (q (w 0x2f0c12d84210085 0x2be408082e10472 0x6d43bb87610e92 0xe742f3886102d2) (w 0x5a43db827b05b6 0x23c01984f5053a 0x1d3441b87648087 0x620b4c77b0f62))))) (q (q (q (q (w 0x7040b440438086 0x10e0218033011e 0x4aa02bc0570561 0x10c14e80730102) (w 0x2bbc3bf412b811e 0x4ae04780430256 0x289c20081710bb9 0x4ac35f87e30ed6)) (q (w 0x23c13d85c70172 0x38a021c043053a 0x38e00c80b9885a 0x150c531800f02dd) (w 0x56c036880102f2 0x18b4074406d8f1e 0x3a621689ed0202 0x70406d89510032))) (q (q (w 0xcc021827b00da 0xc94155406d811e 0x91c15183f50146 0x179c00c842d142a) (w 0x9b43a186a30382 0x1ddc56589eb152e 0x10c03687730ef6 0x3843ca406d8066)) (q (w 0x1b4047c7810fa2 0x10c02a80430066 0x10cc03e40438066 0xdc48b899b097e) (w 0x18fc30387a10ffe 0x19c086825b0166 0x1acc0d080c90a9e 0x25c409b8022806f)))) (q (q (q (w 0x246c11c8a8308ca 0xdc2f180190047 0x246c54186b30b8e 0xde0218033019a) (w 0x33402ac45d01d1 0xde00c829d006e 0x215402280b30ee9 0xdc351877b17b2)) (q (w 0xa4c0d082cb0192 0x2c01980190086 0x24941a9816c806f 0x160402581a90b32) (w 0x3fc32682c503ba 0x5c40a8825b089e 0x2a0c2e382391236 0x164c29084fc808b))) (q (q (w 0x5c4022854f10fa 0x1dec35987650472 0x12e14e80c90b8e 0xb6c02a80450ec1) (w 0x116009829d0192 0x2e042db80970841 0x11400c406d8472 0xcc02180370096)) (q (w 0x1ddc2168398808b 0x6422e8855073a 0x10c019804b008a 0xde0058037053a) (w 0x20ac48381550035 0x1f3c52d848904ce 0x1f440b587b68037 0xdc00c84f50066)))))) (q (q (q (q (q (w 0x200201bc0370372 0x1e3c56f82d90006 0x15444140038ef6 0x11622e885512a2) (w 0x18ec06b806d0f15 0xa44136864d0c5a 0x2b2c5418adf04b6 0xc02281a10026)) (q (w 0x2c02180c90cb2 0x107a022c033006e 0x27dc5c085b7016a 0x2b0c3ae844f099a) (w 0x171c02280010e1e 0x2c32c80130006 0xcc02180c9006e 0xae40b9897a808b))) (q (q (w 0x27ac56586f30656 0x1dcc3bb8a3b152e 0x19640098003008a 0x10c06480370016) (w 0x28ec0af40038066 0xdc001808e8087 0x14840a040038066 0x156c1de82dd0c02)) (q (w 0xbf424f884d1122 0x118c2d04037952e 0x1e44448889d0416 0x116565825f02fe) (w 0x156c10581270c01 0x127c4268997113a 0x65426587cd00ce 0x68412f87b10de6)))) (q (q (q (w 0x6405c80cc8097 0x2b40d940558596 0x29f4022874f0476 0x5fc2f185e7113a) (w 0x1ecc47a8036808b 0xae41fd40378e92 0x8ec51d80ad15a2 0x8ec4af874f00cf)) (q (w 0x118c00a8a97006e 0x21240d0825f008a 0x12c565805502fe 0xde0198003050e) (w 0x1d3a022c2830e91 0xa0c11d806d92be 0x1540bf803702ae 0xcc00182870096))) (q (q (w 0x16d402b88e8806f 0x156165815c8097 0x1d743a2804b125d 0x12e05f870f1586) (w 0x2fc000801300aa 0xde0198003006e 0x1ec400d82830085 0x1e4a00dc7cf0e9a)) (q (w 0x26bc0a940438102 0x1d4202ac7b51746 0x28ec033805782be 0xa44310801300aa) (w 0x1564f58acb152e 0x1a6c3a8813902a5 0x188402a80450506 0x2a5c4f5829104b6))))) (q (q (q (q (w 0x10e0418acb0086 0x17d45ad8321039d 0xb94349812915b2 0x52022c2870596) (w 0x10c0228af300aa 0xcc01b80030036 0x54c141875080ab 0x1540ab83e70c42)) (q (w 0x14a40228acb162e 0xdc00d80030086 0x25dc06040438066 0x24840b885b507ee) (w 0x2040b1876902a2 0x1cc05f80130b8e 0x2fc00080130096 0xcc01b801b0086))) (q (q (w 0xde0d380008037 0xc01986c10f1e 0x26f45da40438036 0x263a007c111001e) (w 0x3e061800f0aea 0x3c3c880151139 0x6c02186c1034e 0xcc01b80330006)) (q (w 0x6a007c01b0006 0x6b200ac003034e 0x6c00180150d82 0xc0198037001e) (w 0xb9456c400f8036 0x6e4d787ce802b 0x1d4c3e8830f0031 0x69c01bc033001e)))) (q (q (q (w 0x1b0415440438006 0x3c00180370086 0x3e0bd84748007 0xcc3eb8a170f79) (w 0xde00c80030eb2 0x2cc01284f10fc1 0x45c1e780c90d96 0x285421687ad014e)) (q (w 0x2c3eb87bd1466 0x1fbc01987870472 0x133420f40258006 0x3fc3de8a3312e2) (w 0x40b8815104aa 0x1b2c2e380250ee2 0x1e1c11c800b0fae 0x32400187ef0066))) (q (q (w 0x57a012c0370032 0x285c00c40439702 0x940d380368097 0x1543608ac480ab) (w 0xc0198037004a 0x1f32012c8dd0007 0xa019c77b1396 0xa1448c40378a36)) (q (w 0x241202ac5790d9e 0x1ecc0d7812d0396 0x19c5c0817480cf 0xdc02a89810032) (w 0xbac35840378006 0xdc0fc898110de 0x71201bc0250006 0xdc3c08239004a))))))) (q (q (q (q (q (q (w 0x27340a7853a806f 0x20942c28123045a 0x17bc1e388dd05fe 0x2b24039c8c505e2) (w 0x1d3a03ec003006e 0x2063e687b3142e 0x20e00182ff006d 0x10b4474813700ad)) (q (w 0x5f405e8bb300ce 0xdc0e3807d0032 0x2b240418003004a 0x172001c003006e) (w 0x2e0403840258096 0x2cc08385b713ee 0x18c067809d018e 0xde00180a50472))) (q (q (w 0xdc00189cb00b1 0x27201bc003014a 0x16400c800317ae 0x1bc01b80cf02fe) (w 0xb2c07140378006 0x18c001806f01e6 0xdc001804b819e 0x15e08a801e806f)) (q (w 0x1e2033c003006e 0x69c02c80450d16 0x32c0488067059a 0xdc03d80bb019e) (w 0x19e001809d00de 0x2ec2538073003d 0x19c46e805900aa 0x6ac05d401f8006)))) (q (q (q (w 0x23740fc8ac900cf 0x19e001806680e3 0x2944048840d0039 0x2ec04e806300ce) (w 0x76001801f00e2 0x2740598a510121 0x18c00e80030176 0x7600f81430006)) (q (w 0x7e2b0852f1199 0xa1c0d3804111b1 0x19e25081048083 0x1c603389230249) (w 0x1ce050829300e9 0xac020801f00e1 0x74039823509be 0x1ed4134877680e3))) (q (q (w 0xac020801f00e2 0x1c600e823509be 0x248c3bd8a170e85 0x7c00c806700e7) (w 0x19e11a84df0082 0x1e1a00dc8cf0035 0x6400d87e904d2 0x70c46686590a86)) (q (w 0x7c46e80670142 0x7411a84df0082 0x1964467401b80e2 0x6c06687b500cf) (w 0x7c26f82350082 0x2dc068401b803a 0x287c0b981310022 0x23a421e844107f2))))) (q (q (q (q (w 0x2cc00d4011815a 0x51c177831c8037 0x2d942348758803f 0x8e40b240418f7a) (w 0xac0a189810b6e 0x1e42038c01b003a 0x280c09a8047027e 0xac08289710de6)) (q (w 0x11e08189811092 0xa2c02d83070931 0x11c004809507c6 0x8d4143801f0316) (w 0x33443c878a808f 0x6c00e8143008e 0x10400c807101ca 0xae00e802b004e))) (q (q (w 0x104416a86370695 0xac0a680a10526 0x127c040402b803a 0x652023c0dd00e6) (w 0xba02dc08108da 0x1ec422e85e705ae 0x9c023828700b6 0x6400d801d0056)) (q (w 0x10600e80270082 0x8d4275889904fd 0x16e11f8132808f 0x26042db8659138a) (w 0x215459c85b680e3 0xa1c02288c105ae 0x2604015801d00e2 0x6c01381670036)))) (q (q (q (w 0x13ac44c86970056 0x740208047046a 0x101411085fe808b 0x1a5c03085890bb6) (w 0x18611a84eb1132 0x302022c0450031 0x16c13382571406 0x1f8414180ad0ade)) (q (w 0x1bc36587bd0eb2 0x3c402287e90fae 0x2604030850f0d3a 0x9c2e38041008e) (w 0x106015801b003a 0x257a022c16b0065 0x5ac02dc7cd1672 0x220a022c0450d82))) (q (q (w 0x11742f382d7005e 0x162c02287b1019a 0x6427a8293004e 0x7400d802b0082) (w 0x1eb451987bc805f 0x11c00c802f0fae 0xbe015801d004e 0xca022c1a701cd)) (q (w 0xce0878019135e 0x1b0400c89af00b5 0x6c017810f0066 0x6200dc02b0082) (w 0x6c075402f9466 0x9c02080a1008a 0x2ea00dc02b003a 0x6c025401d834a)))))) (q (q (q (q (q (w 0x45425c402b8006 0xac0b8805501f6 0xae001801b01a6 0x18a019c93500b1) (w 0x6c0698033037a 0x33c00c804901f6 0x5ac3c540338056 0x13d42c58b2d1642)) (q (w 0x292c27d818e8083 0x10b437983f5026e 0x1f5c3b8879b0f7a 0x6c00c80418082) (w 0x66401580650066 0x47c21440338056 0x155c27b88550b42 0x12842f182b10ab2))) (q (q (w 0x2c8422e875d0f26 0x192c33d40458036 0x2cb2023c227006a 0xac032825f008a) (w 0x11600d80190066 0x1fa43b881450f79 0x19400d80450097 0x11600c80330056)) (q (w 0x16e3b289350f99 0x16c16780b902cd 0x4fc28785a3116e 0x260c43580ef0226) (w 0xc6c11981cf137e 0x6409481611602 0xb9434980150d82 0x19401980450596)))) (q (q (q (w 0x2e5200ac02b0036 0x102015c9af142a 0x5143e7852f138a 0x9c00d87650f62) (w 0x5140b140338006 0xac0b3819b021e 0x12c00d845d135e 0xe0c27e402b8036)) (q (w 0x2be425c84bb0472 0x5ac000877713d2 0x13d42c585c708ba 0xc01380330056) (w 0x6c00a800b1092 0x24d447384d68083 0x1f8411c813712e2 0x1043c387710f7a))) (q (q (w 0x6c2c585c71092 0x9c019802b09ea 0xae00a800b0006 0x64404c83710b89) (w 0xe6421284230aaa 0xe7442a842d142a 0x10622e85e30aae 0x8e457c85dd0561)) (q (w 0x1043b08777023a 0x2c0ac801b0b8e 0x1040b587b48083 0x602020c0030b16) (w 0x1042978a65138a 0x9c00a801b0002 0x601580330006 0x12c2168a6516e1))))) (q (q (q (q (w 0x9c00d80010f7a 0x6401580330006 0x400a80568003 0x540248036802b) (w 0x15400a40018002 0x8432440018002 0xca40ff822909fa 0x12e44a589a90662)) (q (w 0x5140b884bb0f3a 0x5600b84a10b8e 0x242d183c306c5 0x3b41938b010636) (w 0x1a741fc80950296 0x23a4215813f0206 0x261f580ad0596 0x11a015c1450e91))) (q (q (w 0x12ec3ce88f50662 0x12840b88145002a 0x6c05f8013002e 0x288c27c821a802b) (w 0x1e2c28b823b11ea 0x5c40a284bb0972 0xd3400980170942 0x6c05f858b002a)) (q (w 0x4e0158001114e 0x1ed43c98a870ea1 0x2fc00088a70026 0x2414a40138036) (w 0x1a4c00d8741007e 0x12842db813b05ca 0x4c3b4875b0ec2 0x16f2004c0010036)))) (q (q (q (w 0xa24009c2d50052 0x8ec16a81b0802b 0x12e43bb878b0512 0x5340b881450976) (w 0xa2404540178942 0x5e00b80008057 0x5c13980130015 0x4004814d0036)) (q (w 0x4c00a877e8027 0x4004814d0036 0x1d6a009c001114e 0x240a68013002a) (w 0x19a004c0010036 0x35412c401384be 0x1bcc501897109f6 0x4c3da879302e2))) (q (q (w 0x2412f800b0cb2 0x1da2009c001114e 0x6c004801304d2 0x4e01387bc8013) (w 0xb2004c0090031 0x2408a80011406 0x34a004c0010286 0xc04e801b003a)) (q (w 0x600081430012 0x2ac11e823f031d 0x7c09740038b6e 0xa004c235050e) (w 0xe05683f9033a 0x1d8456380cd0f15 0x1eec28a80158562 0x11a200bc7b5023a))))))))) (q (q (q (q (q (q (q (w 0x6e0008757179a 0x173416080030569 0x1d1a00ec0530506 0x14c00e875116c6) (w 0x76189801b8036 0x2cfa00fc0011719 0x14cc03b8177032e 0x2dda016c5610c1e)) (q (w 0x183c016801f00d2 0x1e2a00ec313003a 0x2f0403487b5005a 0x76000801d0f76) (w 0x46200fc05301ed 0x2bfc491403389be 0x7400f80010f0a 0x20dc019876e803f))) (q (q (w 0x42b087850eae 0x2b433a8018806f 0x1a6c04d8018807f 0x7c00e8037007e) (w 0x5e0008016803f 0x2f0c4a586b9001d 0x3343b08af9159a 0x1a438080a90f16)) (q (w 0x8e400b8a650f3a 0x1aac3a487bb0eee 0x400e800b003e 0x765e78018801f) (w 0x641af84350375 0x7200fc4dd07d6 0x18c049801f015a 0x3e000800f00ba)))) (q (q (q (w 0x2c200ec42b0051 0x2fa00fc5fb09ba 0xad2004c00b0012 0x2eb4581401d803a) (w 0x6201bc053174e 0xfe000876f028a 0xfc0d389230f09 0xfe00087e715fe)) (q (w 0x26a00ec01d006d 0x69c01bc01902b2 0x76007803f003a 0x262c1c681e50325) (w 0x249441a89170d72 0x43b78aeb147e 0xce2b08032807f 0x1eac5e686f3007d))) (q (q (w 0xcc2de40418002 0xcc0208037003e 0x24007801f003a 0x78c0c78614803b) (w 0x1c0454c8acd099a 0x1822019c1710de6 0x5341d180d91602 0x113c12d809f056e)) (q (w 0x1bdc3bb891b10ae 0x78c208801f005a 0x2be4566897f149a 0x1c043c580cd0ec2) (w 0x1aac007801700d2 0x743dd87bd0012 0x62004c0270002 0x42400080931482))))) (q (q (q (q (w 0x24031800f003e 0x2a640a485b68013 0xc3a7400f8e02 0x3c2da849f157e) (w 0xa0c001c7010de6 0x6200ec7f50eb2 0x7e00087e7031a 0xac449081e50a59)) (q (w 0x234c449811b01ea 0xafc33f86390cbe 0xfe411f832d0042 0x2b436385b70a7e) (w 0x414186f3093e 0x156c00f84f5005b 0x1f7c24f825f069a 0x1c9c54740378002))) (q (q (w 0x10341f58b1f093a 0x162c01b87568083 0x127c12840378002 0xa0c138813d0a1e) (w 0x7401b8003017e 0x272c3c2401d8002 0x2c00180010fbe 0x9c2001c009003a)) (q (w 0x2fc2018029009e 0x1bcc007401d84e6 0x1e643608784801f 0x16dc000823b0472) (w 0xde00087df093e 0xf41b483f10051 0x106c1f5876709d6 0x4ec360875a8053)))) (q (q (q (w 0x16dc449833b06ce 0x166c31e891b0306 0x1bac2ae855b044e 0x2a640198029093e) (w 0x2437988490e02 0x69c401401d803a 0x8e411f8787031e 0x1bcc3808a990b6e)) (q (w 0xdc00e87e1093e 0x1fa001c0090006 0x2f343ef801d893e 0x64a014c0010f56) (w 0x128c52a8a950e02 0x1e8c199807f094a 0x11624f800e806f 0x240018029006e))) (q (q (w 0xcdc4994003804e 0x1340f1865d054a 0x10408f8a188053 0x90c2cd84670bce) (w 0x1aac5e087b50e02 0x156c00c80010f76 0x243d989e90026 0xcf41aa40378006)) (q (w 0x19cc15283db0652 0x62020c04d03c6 0x8fc02040478486 0x1bac02385b70de6) (w 0x1ecc3ce855b0e02 0x162c23d86ab0f76 0x33405f40418002 0xdc0208012808f)))))) (q (q (q (q (q (w 0xe004800313d2 0x2b41fc8a99031d 0x8f4049802b00ba 0x411c80a5047e) (w 0x257c00080930e02 0xc004806300b2 0x8d414980888027 0x42400e80588057)) (q (w 0x2403180130122 0x10c3f340038006 0x42da800f0faa 0x4e3fd87648013) (w 0x760018a650011 0x120c0b681dd0325 0x133405784a313ee 0x54412a85b7125e))) (q (q (w 0x1f543b78aeb0de6 0x61201bc0011086 0x4a01dc4a30076 0xdc53280530066) (w 0x4e0018843069a 0x7400984dd0119 0x16dc252803a8027 0x1b040168756803b)) (q (w 0x243cc878509ea 0x1f54028823b0472 0x1f7c4af80010fea 0x16d400740098002) (w 0x24007c701003a 0xd34009858b004e 0x118c25840098006 0x8e40c380510b36)))) (q (q (q (w 0x12ec0148005064a 0xe40d18bc30906 0x2be4526867b0452 0x1a43c580cd0ec2) (w 0x86c31d860b03c6 0x1aac38082110c8e 0x43dd89f514ae 0xd342c580270f7a)) (q (w 0x1600480030f62 0x4004c1a70ead 0x760d3874c8027 0xa621f824907ed) (w 0x7401481a700d9 0x2c05f82cd0506 0xa0c00980050006 0x4e002800b017e))) (q (q (w 0x2fc06680690f15 0x400280130f76 0x1eac01787d4800b 0x4e0008003000a) (w 0x1b043c7401d801e 0xa455f402d8e9a 0xa0c034802d087e 0x7400580130053)) (q (w 0x172449a40138006 0x84035855504aa 0x293435c803506ee 0x3343b08af90cf6) (w 0x191c10d80690f16 0x1aac52b82110d06 0x43dd870113ea 0x5c27a80270f7a))))) (q (q (q (q (w 0x1ec4002879d0b16 0x1e2c02380130006 0x400987bb00d2 0x10fc53282b4800b) (w 0x4e0008093019e 0x8fc54c818f07e9 0x10fc36a85b7047a 0x23a402e4017893e)) (q (w 0x5c069843f034e 0x404980cf00b2 0x44067401d8026 0xf2c4fd8b5a8023) (w 0x2aa40c4821d11b6 0xa4c0cf86850b5a 0x37c015803d010e 0x74052801100ba))) (q (q (w 0x5c06984eb046a 0xd3404980cf087e 0x46000801300b2 0x4e36081d900f1) (w 0x1403180030021 0x24404280928023 0x1406780630022 0x4a008c0010006)) (q (w 0x33c0318025034e 0xc03780110016 0x440058065000a 0x27940c687e68007) (w 0x400c80c5114a 0x16dc0ce84be800b 0x8e44a8800704b6 0x8c16d80f91236)))) (q (q (q (w 0x25c43f687f50f0a 0x1e000885f026e 0xc00c8005001e 0x2c16680be800b) (w 0x5fc01f4005800a 0x1bcc00687ab179a 0x3600780010006 0x3400780070031)) (q (w 0x6a003c003000a 0x17c05f817f034e 0x40028003000e 0x269c51d85a0800b) (w 0x157409383b10216 0xe242f1849f05fa 0x1fd43ef89970bca 0x4424843b0fda))) (q (q (w 0x69c4764007801e 0x1400580bf0506 0x1400380010006 0x1e1b780058006) (w 0x1f6a006c1f9003d 0x6421a88a1008a 0xc0038005001a 0x2642338428800b)) (q (w 0xa44332815106ea 0x16d4251848305b6 0x29341da821103c6 0x2be43de8acd0562) (w 0xb0c06684270ec2 0x1c042e6878b0f6a 0x11ec45080691782 0x43dd851f0d56))))))) (q (q (q (w 0x9e40348928800f 0x1edc26080070502 0x400287bb0006 0x1c4f48014800f) (w 0x143dd87b70a3e 0x482002c0010006 0xaac15c862f0cd2 0x130c19689771316)) (q (w 0xf3c52583f50062 0x285409b818d12e2 0x1b1c00c86f3085a 0xc00287d50fda) (w 0xa0c00440078002 0x4003800b017e 0x3c014800a800f 0x144d18005000e))) (w 0x24a002c0010006 0x274031800101fa 0x50006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u90 := (R u26 Z1269 26)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2194715 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u7 Z1118 7),(R u107 (R u105 Z2200 105) 107),Z3321⟩,⟨(R u71 Z313 71),(R u26 Z1390 26),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u6 Z651 6),Z1586,(R (R Z2722 u61 61) u181 181),Z3975⟩,⟨Z916,(R u6 Z1914 6),Z2853,Z4073⟩⟩,⟨⟨Z88,(R u71 Z1156 71),Z2280,Z3388⟩,⟨(R u26 Z424 26),Z1439,(R u57 (R u50 Z2493 50) 57),Z3906⟩,⟨(R u7 Z701 7),(R u1 Z1644 1),(R u50 Z2765 50),(R Z3997 u109 109)⟩,⟨Z951,(R u70 Z1951 70),Z2895,Z4105⟩⟩,⟨⟨Z189,(R u57 Z1229 57),Z2342,Z3519⟩,⟨(R u107 Z507 107),(R u26 Z1499 26),Z2594,Z3932⟩,⟨(R Z760 u32 32),(R Z1768 u43 43),(R Z2805 u114 114),Z4015⟩,⟨Z1031,(R u71 Z1999 71),(R (R Z3102 u122 122) u123 123),(R Z4134 u109 109)⟩⟩,⟨⟨(R u7 Z285 7),Z1333,Z2390,Z3645⟩,⟨Z579,Z1553,Z2681,Z3955⟩,⟨(R u65 Z824 65),Z1847,Z2833,(R Z4037 u106 106)⟩,⟨(R u6 Z1074 6),Z2043,Z3231,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1126 7),(R u107 Z2214 107),Z3352⟩,⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1407 96),Z2462,Z3854⟩,⟨(R u70 Z668 70),(R u96 Z1618 96),(R (R Z2748 u113 113) u125 125),Z3979⟩,⟨Z925,(R u6 Z1923 6),Z2858,Z4078⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1187 u32 32),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3425⟩,⟨(R u26 Z433 26),(R (R Z1453 u61 61) u157 157),(R u57 Z2503 57),Z3916⟩,⟨(R u71 Z714 71),(R u50 Z1696 50),(R u50 Z2770 50),Z4003⟩,⟨(R (R Z977 u52 52) u148 148),(R u7 Z1967 7),(R Z2906 u128 128),Z4110⟩⟩,⟨⟨(R u6 Z257 6),(R u26 Z1272 26),Z2348,Z3547⟩,⟨Z527,(R u96 Z1510 96),(R (R Z2617 u52 52) u179 179),Z3936⟩,⟨(R u96 Z777 96),(R u107 Z1789 107),Z2811,(R Z4021 u106 106)⟩,⟨Z1043,Z2005,Z3178,(R Z4138 u109 109)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1370 u89 89) u123 123),(R Z2404 u43 43),Z3665⟩,⟨(R Z601 u5 5),(R u96 Z1563 96),Z2691,(R Z3961 u109 109)⟩,⟨(R u26 Z847 26),Z1851,Z2837,Z4043⟩,⟨(R u70 Z1089 70),Z2051,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1139 71),(R u107 Z2256 107),Z3375⟩,⟨(R u71 (R u70 Z343 70) 71),Z1411,Z2479,Z3897⟩,⟨(R u70 Z676 70),(R u96 Z1627 96),(R u50 Z2754 50),Z3985⟩,⟨Z931,(R u70 Z1938 70),Z2869,Z4084⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1200 96),Z2333,Z3446⟩,⟨Z443,(R Z1478 u125 125),(R u50 Z2548 50),(R Z3922 u109 109)⟩,⟨(R u71 Z723 71),(R u50 Z1705 50),Z2782,Z4007⟩,⟨Z998,(R u7 Z1976 7),(R Z2910 u128 128),(R Z4115 u106 106)⟩⟩,⟨⟨(R u70 Z272 70),(R u26 Z1280 26),Z2369,Z3610⟩,⟨(R (R Z551 u44 44) u140 140),(R u96 Z1522 96),(R (R Z2641 u113 113) u123 123),Z3941⟩,⟨Z792,Z1806,Z2815,Z4027⟩,⟨Z1057,Z2023,(R (R (R Z3183 u58 58) u61 61) u190 190),Z4143⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1374 u89 89) u123 123),Z2416,Z3690⟩,⟨Z633,(R u96 Z1567 96),(R Z2696 u114 114),Z3967⟩,⟨(R u50 (R u26 Z860 26) 50),Z1869,Z2841,Z4047⟩,⟨(R u70 Z1099 70),Z2061,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1148 71),Z2266,Z3382⟩,⟨(R u1 Z373 1),Z1421,(R Z2485 u128 128),Z3902⟩,⟨(R u7 Z694 7),(R (R u96 Z1636 96) u128 128),(R u50 Z2760 50),Z3991⟩,⟨Z942,(R u70 Z1946 70),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4088⟩⟩,⟨⟨Z163,(R u57 (R u26 Z1220 26) 57),Z2337,Z3500⟩,⟨Z480,(R u26 Z1486 26),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3928⟩,⟨(R u71 Z732 71),(R (R (R Z1744 u97 97) u106 106) u114 114),Z2793,Z4011⟩,⟨Z1003,(R u71 Z1991 71),Z3052,(R Z4120 u106 106)⟩⟩,⟨⟨(R u70 Z277 70),(R (R (R u26 Z1293 26) u58 58) u154 154),Z2382,Z3633⟩,⟨Z575,Z1547,(R (R Z2646 u113 113) u123 123),Z3946⟩,⟨(R u1 Z804 1),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2821,Z4031⟩,⟨(R u6 Z1067 6),Z2034,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4153⟩⟩,⟨⟨(R u71 Z309 71),(R u26 Z1379 26),(R Z2432 u109 109),Z3746⟩,⟨(R u6 Z644 6),Z1575,Z2707,Z3971⟩,⟨Z898,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2846,(R Z4068 u109 109)⟩,⟨Z1105,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3317,Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1120 7),(R u107 Z2201 107),Z3323⟩,⟨(R u71 (R Z314 u69 69) 71),(R u26 Z1391 26),(R (R Z2459 u64 64) u176 176),Z3820⟩,⟨(R u6 Z653 6),(R u96 Z1614 96),(R (R Z2724 u61 61) u181 181),Z3976⟩,⟨Z919,(R u6 Z1918 6),Z2854,Z4074⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1158,(R (R (R Z2297 u41 41) u61 61) u173 173),Z3390⟩,⟨Z425,Z1440,(R u57 (R u50 Z2496 50) 57),Z3909⟩,⟨(R u7 Z703 7),(R u1 Z1647 1),(R u50 Z2766 50),(R Z3998 u109 109)⟩,⟨(R (R Z973 u52 52) u148 148),Z1958,Z2898,Z4107⟩⟩,⟨⟨Z190,(R u57 Z1231 57),Z2343,Z3524⟩,⟨(R u107 Z510 107),(R u26 Z1500 26),Z2607,Z3933⟩,⟨(R Z763 u32 32),(R Z1772 u43 43),Z2806,Z4017⟩,⟨Z1034,(R u71 Z2002 71),(R (R Z3103 u123 123) u128 128),(R Z4135 u109 109)⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1344 u59 59) u155 155),Z2392,Z3651⟩,⟨Z580,(R Z1555 u32 32),Z2682,Z3956⟩,⟨(R u65 Z830 65),Z1848,Z2834,(R Z4039 u109 109)⟩,⟨(R u6 Z1076 6),Z2045,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1127 7),(R (R u107 Z2221 107) u123 123),Z3353⟩,⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1408 96),Z2470,Z3866⟩,⟨(R u70 Z670 70),(R u96 Z1621 96),(R Z2750 u125 125),Z3980⟩,⟨Z926,(R u6 Z1924 6),Z2859,(R Z4079 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1189 u32 32),Z2329,Z3427⟩,⟨Z434,(R (R Z1454 u61 61) u157 157),(R u57 Z2505 57),(R Z3917 u106 106)⟩,⟨(R u71 Z717 71),Z1698,(R u50 Z2771 50),Z4004⟩,⟨Z979,(R u7 Z1968 7),(R Z2907 u128 128),Z4111⟩⟩,⟨⟨(R u6 Z263 6),(R u26 Z1274 26),Z2351,Z3550⟩,⟨Z532,(R u96 Z1511 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3937⟩,⟨(R u96 Z781 96),(R Z1795 u97 97),Z2812,(R Z4023 u109 109)⟩,⟨Z1045,Z2011,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4139 u109 109)⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1371 u89 89) u123 123),(R u107 Z2413 107),Z3666⟩,⟨(R Z602 u5 5),(R u96 Z1564 96),Z2692,(R Z3962 u109 109)⟩,⟨(R u50 (R u26 Z854 26) 50),Z1852,Z2838,Z4044⟩,⟨(R u70 Z1093 70),Z2054,(R (R (R Z3237 u59 59) u61 61) u191 191),Z4162⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1142 71),(R u107 Z2257 107),Z3376⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1418 96),(R Z2482 u128 128),Z3898⟩,⟨(R u70 Z679 70),(R u96 Z1630 96),Z2755,Z3986⟩,⟨Z933,(R u70 Z1940 70),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4085⟩⟩,⟨⟨Z141,(R u96 Z1204 96),Z2334,Z3469⟩,⟨(R (R (R Z472 u73 73) u90 90) u106 106),(R (R Z1479 u89 89) u125 125),(R u50 Z2551 50),Z3923⟩,⟨(R u71 Z727 71),(R u50 Z1707 50),Z2783,Z4008⟩,⟨Z1000,(R u7 Z1977 7),(R Z2911 u128 128),(R Z4117 u106 106)⟩⟩,⟨⟨(R u70 Z273 70),(R u26 Z1283 26),Z2371,Z3611⟩,⟨(R (R Z552 u44 44) u140 140),(R u96 Z1523 96),(R (R Z2642 u113 113) u123 123),Z3943⟩,⟨(R u1 Z795 1),Z1812,Z2817,Z4028⟩,⟨(R u6 Z1060 6),Z2025,Z3204,Z4144⟩⟩,⟨⟨(R u71 Z302 71),Z1375,Z2418,Z3696⟩,⟨(R u6 Z635 6),(R u96 Z1569 96),(R Z2699 u114 114),Z3968⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1874 u5 5),Z2843,Z4063⟩,⟨(R u70 Z1100 70),Z2135,(R (R Z3261 u125 125) u128 128),Z4166⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1152 71),Z2267,Z3384⟩,⟨(R u1 Z376 1),(R Z1425 u90 90),(R Z2486 u128 128),Z3903⟩,⟨(R u7 Z695 7),(R (R u96 Z1637 96) u128 128),Z2761,Z3992⟩,⟨Z945,(R u70 Z1947 70),Z2886,Z4089⟩⟩,⟨⟨Z164,(R u57 (R u26 Z1223 26) 57),Z2339,Z3501⟩,⟨(R Z496 u43 43),(R u26 Z1487 26),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3929⟩,⟨Z735,Z1746,Z2794,Z4012⟩,⟨Z1004,(R u71 Z1993 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4121 u106 106)⟩⟩,⟨⟨(R u70 Z278 70),(R (R (R u26 Z1294 26) u58 58) u154 154),Z2384,Z3635⟩,⟨Z576,Z1549,Z2678,Z3949⟩,⟨(R u1 Z806 1),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2823,Z4033⟩,⟨(R u6 Z1069 6),Z2035,(R (R Z3208 u125 125) u128 128),Z4154⟩⟩,⟨⟨(R u71 Z310 71),Z1384,Z2435,Z3754⟩,⟨(R u6 Z647 6),Z1576,Z2712,Z3972⟩,⟨Z900,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2847,Z4069⟩,⟨Z1110,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318,Z1110⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1122 7),(R u107 Z2205 107),Z3328⟩,⟨Z315,Z1395,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u70 Z661 70),(R u96 Z1615 96),(R (R Z2726 u61 61) u181 181),Z3977⟩,⟨Z921,(R u6 Z1920 6),Z2855,Z4075⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1163,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3417⟩,⟨Z428,(R (R Z1450 u61 61) u157 157),(R u57 (R u50 Z2497 50) 57),Z3910⟩,⟨(R u7 Z704 7),(R u1 Z1650 1),Z2767,Z3999⟩,⟨(R (R Z975 u52 52) u148 148),(R u7 Z1962 7),Z2901,Z4108⟩⟩,⟨⟨(R u6 Z255 6),(R u57 Z1232 57),Z2345,Z3545⟩,⟨(R u107 Z519 107),(R Z1505 u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩,⟨(R u96 Z771 96),(R u107 Z1777 107),Z2807,Z4018⟩,⟨Z1039,(R u71 Z2003 71),(R (R Z3104 u122 122) u128 128),(R Z4136 u109 109)⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1345 u59 59) u155 155),Z2396,Z3661⟩,⟨Z590,(R u96 Z1561 96),Z2683,(R Z3957 u106 106)⟩,⟨(R (R Z840 u89 89) u113 113),Z1849,Z2835,Z4040⟩,⟨(R u6 Z1077 6),Z2048,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4159⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u7 Z1129 7),(R u107 Z2254 107),Z3372⟩,⟨(R u7 (R u6 Z319 6) 7),Z1409,Z2474,Z3868⟩,⟨(R u70 Z673 70),(R u96 Z1624 96),(R (R Z2752 u113 113) u125 125),Z3981⟩,⟨Z928,(R u6 Z1925 6),Z2862,(R Z4081 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1194 96),Z2330,Z3443⟩,⟨(R u26 Z437 26),(R (R Z1476 u89 89) u125 125),(R u57 Z2506 57),(R Z3918 u106 106)⟩,⟨(R u71 Z720 71),(R u50 Z1701 50),Z2777,Z4005⟩,⟨Z984,(R u7 Z1973 7),Z2908,Z4112⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u26 Z1275 26),Z2353,Z3598⟩,⟨Z538,Z1516,Z2626,Z3938⟩,⟨(R u96 Z784 96),Z1799,Z2813,Z4024⟩,⟨Z1048,Z2017,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4141⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1372 u89 89) u123 123),(R u107 Z2414 107),Z3668⟩,⟨Z609,(R u96 Z1565 96),Z2693,Z3963⟩,⟨(R u26 Z856 26),Z1860,Z2839,Z4045⟩,⟨(R u70 Z1095 70),Z2059,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1144 71),(R u107 Z2258 107),Z3378⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1419 96),Z2483,Z3900⟩,⟨Z686,(R u96 Z1634 96),(R u50 Z2758 50),Z3987⟩,⟨Z937,(R u70 Z1941 70),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4086⟩⟩,⟨⟨Z161,(R u96 Z1207 96),Z2335,Z3470⟩,⟨Z474,(R (R Z1480 u89 89) u125 125),(R u50 Z2560 50),Z3924⟩,⟨(R u71 Z729 71),(R u50 Z1710 50),Z2787,Z4009⟩,⟨Z1001,(R u7 Z1978 7),(R u57 Z2927 57),(R Z4118 u106 106)⟩⟩,⟨⟨(R u70 Z274 70),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R Z2377 u106 106) u109 109),Z3613⟩,⟨(R (R Z553 u44 44) u140 140),(R Z1532 u90 90),(R (R Z2644 u113 113) u123 123),Z3944⟩,⟨(R u1 Z798 1),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2818,Z4029⟩,⟨(R u6 Z1063 6),Z2028,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4145⟩⟩,⟨⟨(R u71 Z303 71),(R u26 Z1377 26),(R u107 Z2425 107),Z3742⟩,⟨(R u6 Z638 6),(R u96 Z1570 96),Z2700,Z3969⟩,⟨(R (R Z896 u90 90) u114 114),(R Z1875 u5 5),Z2844,Z4065⟩,⟨(R u70 Z1102 70),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3262 u123 123) u128 128),Z4167⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1153 71),Z2268,Z3385⟩,⟨(R u1 Z379 1),Z1428,(R Z2487 u128 128),Z3904⟩,⟨(R u7 Z697 7),(R (R u96 Z1638 96) u128 128),Z2762,(R Z3993 u106 106)⟩,⟨Z947,(R u70 Z1949 70),Z2888,(R Z4102 u106 106)⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1225 26) 57),Z2340,Z3505⟩,⟨(R Z500 u43 43),(R u26 Z1488 26),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3930⟩,⟨Z739,Z1749,(R Z2802 u114 114),Z4013⟩,⟨(R Z1025 u5 5),(R u71 Z1994 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4122 u106 106)⟩⟩,⟨⟨(R u70 Z279 70),(R (R (R u26 Z1295 26) u58 58) u154 154),Z2385,Z3641⟩,⟨Z577,Z1550,Z2679,Z3950⟩,⟨(R u1 Z811 1),Z1831,Z2824,Z4034⟩,⟨(R u6 Z1071 6),Z2039,(R (R Z3209 u122 122) u125 125),Z4155⟩⟩,⟨⟨(R u71 Z311 71),Z1385,Z2450,Z3756⟩,⟨(R u6 Z648 6),Z1578,Z2713,Z3973⟩,⟨Z907,Z1905,Z2849,Z4071⟩,⟨(R u7 Z1113 7),(R u107 (R u105 Z2197 105) 107),Z3319,(R u7 Z1113 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1124 7),(R u107 (R u105 Z2207 105) 107),Z3351⟩,⟨(R u7 (R u6 Z316 6) 7),(R u96 Z1406 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u70 Z667 70),(R u96 Z1616 96),(R (R Z2747 u113 113) u125 125),Z3978⟩,⟨Z924,(R u6 Z1921 6),Z2856,Z4076⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1184 u32 32),(R (R (R Z2301 u41 41) u61 61) u173 173),Z3424⟩,⟨(R u26 Z431 26),(R (R Z1451 u61 61) u157 157),(R u57 Z2499 57),Z3912⟩,⟨(R u7 Z706 7),Z1693,Z2768,Z4000⟩,⟨(R (R Z976 u52 52) u148 148),(R u7 Z1965 7),Z2904,Z4109⟩⟩,⟨⟨(R u6 Z256 6),(R u57 Z1234 57),Z2346,Z3546⟩,⟨(R Z521 u73 73),(R u96 Z1509 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩,⟨(R u96 Z775 96),(R u107 Z1780 107),Z2808,Z4020⟩,⟨Z1041,(R u71 Z2004 71),Z3158,(R Z4137 u109 109)⟩⟩,⟨⟨(R u7 Z294 7),(R (R Z1346 u59 59) u155 155),Z2398,Z3663⟩,⟨Z599,(R u96 Z1562 96),Z2690,(R Z3958 u106 106)⟩,⟨Z845,Z1850,Z2836,Z4042⟩,⟨(R u70 Z1086 70),Z2049,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4160⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1130 7),(R u107 Z2255 107),Z3373⟩,⟨(R u71 (R u70 Z342 70) 71),Z1410,Z2476,Z3896⟩,⟨(R u70 Z674 70),(R u96 Z1625 96),Z2753,Z3982⟩,⟨Z929,(R u70 Z1935 70),Z2863,Z4082⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1198 96),Z2332,Z3445⟩,⟨(R u26 Z440 26),(R (R Z1477 u89 89) u125 125),(R u50 Z2547 50),(R Z3921 u109 109)⟩,⟨(R u71 Z721 71),Z1704,Z2781,Z4006⟩,⟨Z990,(R u7 Z1974 7),(R Z2909 u128 128),(R (R Z4114 u106 106) u109 109)⟩⟩,⟨⟨(R u70 Z271 70),(R u26 Z1277 26),Z2354,Z3602⟩,⟨(R (R Z550 u44 44) u140 140),Z1517,Z2630,Z3940⟩,⟨Z787,Z1800,Z2814,Z4026⟩,⟨(R Z1053 u69 69),Z2019,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4142⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1373 u123 123),(R u107 Z2415 107),Z3689⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R u96 Z1566 96),(R Z2694 u114 114),Z3964⟩,⟨(R u50 Z858 50),Z1866,Z2840,Z4046⟩,⟨(R u70 Z1097 70),Z2060,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4164⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1146 71),(R u107 Z2259 107),Z3380⟩,⟨(R u1 Z370 1),(R u96 Z1420 96),(R Z2484 u128 128),Z3901⟩,⟨(R u7 Z691 7),(R (R u96 Z1635 96) u128 128),(R u50 Z2759 50),Z3988⟩,⟨Z939,(R u70 Z1944 70),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4087⟩⟩,⟨⟨Z162,Z1212,Z2336,Z3472⟩,⟨Z477,Z1481,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3927⟩,⟨(R u71 Z730 71),Z1715,Z2788,Z4010⟩,⟨Z1002,(R u71 Z1988 71),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R Z4119 u106 106)⟩⟩,⟨⟨(R u70 Z276 70),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R Z2380 u106 106) u109 109),Z3632⟩,⟨Z574,Z1534,(R Z2645 u123 123),Z3945⟩,⟨(R u1 Z800 1),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2820,Z4030⟩,⟨(R u6 Z1065 6),Z2033,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4146⟩⟩,⟨⟨(R u71 Z308 71),(R u26 Z1378 26),(R u107 Z2427 107),Z3743⟩,⟨(R u6 Z641 6),Z1573,Z2703,Z3970⟩,⟨(R (R Z897 u90 90) u114 114),Z1881,Z2845,(R Z4066 u106 106)⟩,⟨(R u70 Z1103 70),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R Z3263 u123 123) u125 125),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1155 71),Z2269,Z3386⟩,⟨Z421,Z1431,(R u57 (R u50 Z2490 50) 57),Z3905⟩,⟨(R u7 Z700 7),(R (R u96 Z1639 96) u128 128),(R u50 Z2764 50),(R Z3994 u106 106)⟩,⟨Z950,(R u70 Z1950 70),Z2889,(R Z4104 u109 109)⟩⟩,⟨⟨Z188,(R u57 (R u26 Z1226 26) 57),Z2341,Z3517⟩,⟨Z506,Z1490,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3931⟩,⟨Z746,Z1752,(R Z2804 u114 114),Z4014⟩,⟨(R Z1027 u5 5),(R u71 Z1997 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4132 u109 109)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1322,Z2386,Z3644⟩,⟨Z578,Z1552,Z2680,Z3952⟩,⟨(R u65 Z821 65),Z1846,Z2829,Z4036⟩,⟨(R u6 Z1073 6),Z2042,Z3211,Z4156⟩⟩,⟨⟨(R u71 Z312 71),(R u26 Z1389 26),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u6 Z650 6),Z1579,(R (R Z2721 u61 61) u181 181),Z3974⟩,⟨Z913,(R u6 Z1912 6),Z2850,Z4072⟩,⟨(R u7 Z1116 7),(R u107 (R u105 Z2198 105) 107),Z3320,(R u7 Z1116 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
