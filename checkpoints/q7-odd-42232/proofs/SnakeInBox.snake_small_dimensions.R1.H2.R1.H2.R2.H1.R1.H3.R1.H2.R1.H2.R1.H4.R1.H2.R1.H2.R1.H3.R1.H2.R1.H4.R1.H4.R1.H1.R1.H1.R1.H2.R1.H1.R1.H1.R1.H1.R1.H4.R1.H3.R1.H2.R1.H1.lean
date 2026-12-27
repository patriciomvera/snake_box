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
private def s2466541 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 97318121824393) (lf 14027432139) (lf 9372026984762366017710)) (node (node (lf 270353) (lf 17046757502) (lf 270353) (lf 270353)) (lf 62125695688745) (lf 14899937478) (lf 17249067261)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (lf 12416622761) (lf 193520556703776) (lf 3424547)) (node (lf 15100813465) (lf 1153024871049330848) (lf 130857723322570) (lf 3391829))) (node (node (node (lf 565253) (lf 12214902838) (lf 565253) (lf 565253)) (lf 129204361732267) (lf 7449731147) (lf 141303419363561)) (node (node (lf 84672462880915) (lf 15435874321) (lf 84672462880915) (lf 84672462880915)) (lf 3557187603) (lf 122610379350171) (lf 3162371)) (node (node (lf 1286173) (lf 16644522042) (lf 1286173) (lf 1286173)) (lf 11584834534455803985946) (lf 6913024067) (lf 3211569)) (node (lf 29140078370853) (lf 565315) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 684626317392527492) (lf 16912449541) (lf 684626317392527492) (lf 684626317392527492)) (lf 7315267629) (lf 53331750412361) (lf 203416228479026)) (node (node (lf 30238247673875) (lf 10201137176) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 1135030266232520860) (lf 3293449)) (node (node (lf 14832345237) (lf 138553095848026) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 1612349146650951718) (lf 3359035)) (node (lf 56628003282983) (lf 15503843527) (lf 62129856929895) (lf 3457387))) (node (node (node (lf 385041) (lf 1105992) (lf 385041) (lf 385041)) (lf 3288719399) (lf 1080987069898670224) (lf 208915598770236)) (node (node (lf 10330320810210796666888) (lf 128654135607336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282282134) (lf 140202833862863) (lf 3227927)) (node (node (lf 10671579287) (lf 139653681234026) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 136355549880488) (lf 3342663)) (node (lf 6715398561535624495238) (lf 120410282221763) (lf 140203907735787) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 14027432133) (lf 1974385)) (node (node (lf 1319057) (lf 11275477032) (lf 1319057) (lf 1319057)) (lf 11216124826914660876304) (lf 16711950553) (lf 17249067249)) (node (node (lf 10404368998033204142098) (lf 126456051843126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416524441) (lf 123709890896033) (lf 3162407)) (node (lf 2885984291) (lf 5033746499) (lf 130857655943338) (lf 3539285))) (node (node (node (lf 1613957) (lf 1089608) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 14027448523) (lf 132507057660081)) (node (node (lf 29139004497941) (lf 16107044881) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 122060556427418) (lf 3227907)) (node (node (lf 2214830101) (lf 15033172040) (lf 2214830101) (lf 2214830101)) (lf 12617998506) (lf 7315677253) (lf 3391797)) (node (lf 88253503491431971867082756) (lf 630853) (lf 139104396091627) (lf 3457381))) (node (node (node (lf 630801) (lf 139271) (lf 630801) (lf 630801)) (lf 11879686315) (lf 62127843418185) (lf 16913465524)) (node (node (lf 87421443301523) (lf 128653061865496) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 69825498701915) (lf 3260685)) (node (node (lf 2214846487) (lf 131956428636256) (lf 2214846487) (lf 2214846487)) (lf 12685107373) (lf 130857454854342) (lf 3522875)) (node (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 69826572574823) (lf 3162479))) (node (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 6107586627) (lf 2089087)) (node (node (lf 10330428900450345582600) (lf 139649252048936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772715033) (lf 14967070879) (lf 3522841)) (node (node (lf 1318945) (lf 16913465468) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 61030211084331) (lf 3457353)) (node (lf 26940786663461) (lf 129206509461699) (lf 132507192058063) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 1187973) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 1543675923) (lf 12215001142) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 136354476007576) (lf 141304224686305)) (node (node (lf 120407060603027) (lf 138550679928886) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 9445746397716005126304) (lf 3408169)) (node (lf 11208532131) (lf 13624713411) (lf 62129722712109) (lf 3490139))) (node (node (node (lf 581639) (lf 15435874309) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 13893198023) (lf 9445818464107210014896)) (node (node (lf 83417800140907063963435012) (lf 16912449553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 29140480991253) (lf 123709890977997) (lf 3416479)) (node (node (lf 10805813403) (lf 2031688) (lf 10805813403) (lf 10805813403)) (lf 12550750362) (lf 195720318304292) (lf 3522869)) (node (lf 774711505958748292) (lf 1630279) (lf 139104127639725) (lf 3408231))) (node (node (node (lf 1286289) (lf 11275395112) (lf 1286289) (lf 1286289)) (lf 12685025453) (lf 101553901283135817486237712) (lf 16712016089)) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (lf 11437260579666835947542) (lf 69825364451359) (lf 3211535)) (node (node (lf 4228112411) (lf 128658296356966) (lf 4228112411) (lf 4228112411)) (lf 103916399665309) (lf 130857387475110) (lf 3162431)) (node (lf 127004935774371) (lf 1663051) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 1302663) (lf 15704580202) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 22817685524) (lf 210015244501054)) (node (node (lf 6789122479188201341064) (lf 119858847760436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639157) (lf 17114587295) (lf 3277083)) (node (lf 10625473221738958618640) (lf 12685090977) (lf 61030076801067) (lf 3195211)) (node (lf 31338833158153) (lf 1053955576194228418) (lf 140203773485287) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 11275378728) (lf 1089541) (lf 1089541)) (lf 58827831861283) (lf 5436465227) (lf 1657386792527724592)) (node (node (lf 82814444134824463330082835) (lf 14630469649) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855234388183685070992) (lf 1558297154224275482) (lf 17249018097)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 876643) (lf 3195179)) (node (lf 1351717) (lf 4899512387) (lf 8389533805) (lf 3408225))) (node (node (node (lf 1630343) (lf 16107044869) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 702645114753925252) (lf 92369177608216) (lf 702645114753925252) (lf 702645114753925252)) (lf 33538661720085) (lf 139103053766813) (lf 3547567)) (node (node (lf 10805813397) (lf 126458467762266) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 1892455) (lf 3473719)) (node (lf 1368103) (lf 12027736546106338197510) (lf 1135039063399415980) (lf 3539303))) (node (node (node (lf 1679517) (lf 12214919222) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 132506252353743) (lf 2072701)) (node (node (lf 12282224791) (lf 11274879016) (lf 12282224791) (lf 12282224791)) (lf 12349530278) (lf 123710025195679) (lf 3326223)) (node (node (lf 6375858207) (lf 139653412798566) (lf 6375858207) (lf 6375858207)) (lf 12685058205) (lf 136905372803241) (lf 3391811)) (node (lf 100617059360931) (lf 12175328519692063703115) (lf 69826438291535) (lf 3506545))) (node (node (node (lf 1695903) (lf 2031751) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 14967054535) (lf 17181958382)) (node (node (lf 7969822190145161560200) (lf 131953475846196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622839) (lf 1585320401457250336) (lf 3211553)) (node (lf 10805829785) (lf 140750106329264) (lf 131407546245323) (lf 3178833)) (node (lf 10920724715757726105608) (lf 7315497035) (lf 140203773485231) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160359) (lf 13758980293) (lf 8855513644349823500462)) (node (node (lf 401425) (lf 10200743953) (lf 401425) (lf 401425)) (lf 62125695672361) (lf 14899937430) (lf 141304358969585)) (node (node (lf 50031738740763) (lf 12214403126) (lf 50031738740763) (lf 50031738740763)) (lf 12416622745) (lf 123710025212065) (lf 3457315)) (node (lf 8264866511433774596240) (lf 1597507) (lf 130857723322538) (lf 3424597))) (node (node (node (lf 1122437) (lf 12482723845) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 6375989319) (lf 132507192074449)) (node (node (lf 1220629) (lf 15436226662) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 121510733373595) (lf 3187075)) (node (node (lf 2214830107) (lf 138550948364346) (lf 2214830107) (lf 2214830107)) (lf 11584825526706189451290) (lf 6913024035) (lf 3244337)) (node (lf 3020234789) (lf 5167980613) (lf 8389501005) (lf 3375461))) (node (node (node (lf 756683911430455428) (lf 16912523388) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094009381) (lf 62127843434569) (lf 2072825)) (node (node (lf 30238650343447) (lf 119856968712216) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608667668) (lf 1135028616763637916) (lf 3178765)) (node (node (lf 14832607389) (lf 139652607492186) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 131407277777095) (lf 3391803)) (node (lf 56628540153895) (lf 1035941177349128326) (lf 69826572574827) (lf 3539307))) (node (node (node (lf 647185) (lf 14630469639) (lf 647185) (lf 647185)) (lf 4228259887) (lf 745555) (lf 16980484317)) (node (node (lf 10330428900450345598996) (lf 131952670539816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515577) (lf 140202833862815) (lf 3408153)) (node (node (lf 14966579355) (lf 16644964464) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 1925227) (lf 3375433)) (node (lf 8486285992611741450374) (lf 129206375243971) (lf 132507192090831) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 1089543) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 14832771277) (lf 62129856946225)) (node (node (lf 1450129) (lf 12080021521) (lf 1450129) (lf 1450129)) (lf 11879702701) (lf 15101272217) (lf 17249067233)) (node (node (lf 102815008792731) (lf 128655075131446) (lf 102815008792731) (lf 102815008792731)) (lf 16711622825) (lf 123709622460577) (lf 3211559)) (node (lf 6644080675) (lf 6644392003) (lf 1941613) (lf 3359067))) (node (node (node (lf 73735) (lf 14630821978) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 14027448519) (lf 141303419314353)) (node (node (lf 1946361877) (lf 16107315312) (lf 1946361877) (lf 1946361877)) (lf 3959840787) (lf 999920078253801626) (lf 3260675)) (node (node (lf 4093911069) (lf 15435874376) (lf 4093911069) (lf 4093911069)) (lf 12617998490) (lf 7315677221) (lf 3424565)) (node (lf 95119098552483) (lf 13222035588) (lf 132507057873101) (lf 3506533))) (node (node (node (lf 368669) (lf 10200743943) (lf 368669) (lf 368669)) (lf 11611234469) (lf 62128917192781) (lf 17249018089)) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930791) (lf 69825498701903) (lf 3293453)) (node (node (lf 4228128799) (lf 16644833376) (lf 4228128799) (lf 4228128799)) (lf 12685107357) (lf 130857454854310) (lf 3178813)) (node (lf 88859811120685952352403462) (lf 1477220814650114056) (lf 62129856897103) (lf 3285391))) (node (node (node (lf 1302673) (lf 15435874311) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 6107586579) (lf 69826438225983)) (node (node (lf 101715631349911) (lf 100067638165556) (lf 101715631349911) (lf 101715631349911)) (lf 31339638497305) (lf 140202699612367) (lf 3162395)) (node (node (lf 53328528793629) (lf 17047683198) (lf 53328528793629) (lf 53328528793629)) (lf 69823216672799) (lf 59930565173323) (lf 3490121)) (node (lf 31338833174565) (lf 129207314800843) (lf 132507192058031) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 10200743941) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 1812111379) (lf 12482723857) (lf 1812111379) (lf 1812111379)) (lf 132503030833321) (lf 1794139) (lf 17249050865)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399019) (lf 9445746397715736690848) (lf 3424553)) (node (lf 11476967587) (lf 13624729795) (lf 8389501035) (lf 3277151))) (node (node (node (lf 1122439) (lf 15436128358) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 14966972619) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 16912621692) (lf 99516071190675) (lf 99516071190675)) (lf 33538930286629) (lf 139103322218715) (lf 3449251)) (node (node (lf 10537361557) (lf 16912449608) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 195719646969892) (lf 3359031)) (node (lf 810740302977712260) (lf 56629748359235) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 1417361) (lf 12080021511) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 101553901350691461298487312) (lf 16712016057)) (node (node (lf 12282175639) (lf 98967321215016) (lf 12282175639) (lf 12282175639)) (lf 11437233557518980268054) (lf 12913153249393756454942) (lf 3244303)) (node (node (lf 6375596059) (lf 131956831289446) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 136905372803303) (lf 3277119)) (node (lf 100617059377319) (lf 58829979607107) (lf 69826438324327) (lf 3441009))) (node (node (node (lf 1433735) (lf 16107044871) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 186922480205844) (lf 1720444884026638398)) (node (node (lf 7969822190145161576596) (lf 123157382692916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974313) (lf 9371954918371161129118) (lf 3440925)) (node (lf 10625756950164884652048) (lf 12685025441) (lf 13355938164705535475786) (lf 3244363)) (node (lf 89462576903014139050622984) (lf 1679437) (lf 131407411994831) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 12080021509) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 5436465223) (lf 141303419363565)) (node (node (lf 10134659219) (lf 14630920282) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 1558297154224209946) (lf 17249018081)) (node (node (lf 120409073868947) (lf 126456320278586) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 811075) (lf 3260715)) (node (lf 29139809902627) (lf 4899512387) (lf 7584194637) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 16107217008) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 16040845519) (lf 811091)) (node (node (lf 810733704834072708) (lf 98966247473176) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363464596172608782372) (lf 139103322218701) (lf 3383707)) (node (node (lf 12684894365) (lf 128657491050586) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 1612349146651181126) (lf 3522871)) (node (lf 30239321546787) (lf 13893165251) (lf 1080994218401956012) (lf 3359083))) (node (node (node (lf 1679533) (lf 12482723847) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 132506252353741) (lf 25502392428)) (node (node (lf 6715326495144419672198) (lf 119858042454056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12349530262) (lf 15101321423) (lf 3522835)) (node (node (lf 10805829787) (lf 131957099724906) (lf 10805829787) (lf 10805829787)) (lf 16980091061) (lf 136355549880550) (lf 3162439)) (node (lf 127005338427555) (lf 113813212455107) (lf 69826438291503) (lf 3359091))) (node (node (node (lf 1695919) (lf 16912449543) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 14967054487) (lf 17181958366)) (node (node (lf 1269787) (lf 16644472884) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 193520556818464) (lf 3244321)) (node (lf 15100813471) (lf 140750106329248) (lf 131407546245291) (lf 3211601)) (node (lf 10920724719606218145800) (lf 5436448837) (lf 140203773452495) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 128105521225897) (lf 14832738507) (lf 9372026984762365821102)) (node (node (lf 663569) (lf 10201735192) (lf 663569) (lf 663569)) (lf 11215841098488869093392) (lf 14497136790) (lf 141304358969569)) (node (node (lf 50031738707987) (lf 119858981978166) (lf 50031738707987) (lf 50031738707987)) (lf 16711622837) (lf 123710025113761) (lf 3522851)) (node (lf 1335331) (lf 4765294659) (lf 1071986469458493610) (lf 3473749))) (node (node (node (lf 1220741) (lf 12483338298) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 7449731143) (lf 141303419347177)) (node (node (lf 1677893651) (lf 15704342545) (lf 1677893651) (lf 1677893651)) (lf 3691405347) (lf 122610245001371) (lf 3195139)) (node (node (lf 1946378261) (lf 139650460008506) (lf 1946378261) (lf 1946378261)) (lf 11584834533905444192282) (lf 7181459523) (lf 3309873)) (node (lf 3557105701) (lf 5167980613) (lf 8389500973) (lf 3391845))) (node (node (node (lf 237585) (lf 17046683653) (lf 237585) (lf 237585)) (lf 7315234853) (lf 62128917192783) (lf 2039989)) (node (node (lf 10256524826167014998022) (lf 123155503644696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148056213) (lf 1135030266232406172) (lf 3195149)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 11658900734477227884572) (lf 131407277777063) (lf 3440955)) (node (lf 56628540137507) (lf 44535120453701) (lf 62129856929871) (lf 3178861))) (node (node (node (lf 385055) (lf 14630838362) (lf 385055) (lf 385055)) (lf 7449485359) (lf 680003) (lf 16980484285)) (node (node (lf 10330428896601853558792) (lf 16644374568) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772813353) (lf 14967070927) (lf 3424537)) (node (node (lf 14966579351) (lf 138554572243056) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 61030211084387) (lf 3408201)) (node (lf 8486322021408760414342) (lf 129207314784459) (lf 132507192090799) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 1106053) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 15906513101) (lf 62129856716849)) (node (node (lf 1712273) (lf 12080783412) (lf 1712273) (lf 1712273)) (lf 11879702697) (lf 16711884953) (lf 141304224751857)) (node (node (lf 120407194837147) (lf 131953610063926) (lf 120407194837147) (lf 120407194837147)) (lf 16711622809) (lf 9445746397716005191888) (lf 3309863)) (node (lf 6644129827) (lf 97322144410151951708749891) (lf 7584194667) (lf 3391835))) (node (node (node (lf 188423) (lf 15033171973) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 14966989007) (lf 132506789224625)) (node (node (lf 3556974613) (lf 2031633) (lf 3556974613) (lf 3556974613)) (lf 1482805) (lf 120960977551514) (lf 3326211)) (node (node (lf 4093878293) (lf 15704342600) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 7315431461) (lf 3473717)) (node (lf 99517413499043) (lf 112163408068740) (lf 132507057873069) (lf 3539301))) (node (node (node (lf 630813) (lf 10201653272) (lf 630813) (lf 630813)) (lf 12684992683) (lf 62128917192777) (lf 17249018073)) (node (node (lf 10268893331) (lf 16644243480) (lf 10268893331) (lf 10268893331)) (lf 34638441930775) (lf 69825498701855) (lf 3326221)) (node (node (lf 6375612447) (lf 138553498501216) (lf 6375612447) (lf 6375612447)) (lf 16980091067) (lf 127558852591782) (lf 3277117)) (node (lf 96218610196643) (lf 1477224663142154248) (lf 62129856897071) (lf 3309935))) (node (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 5570600981) (lf 210015244632158)) (node (node (lf 119309428007061) (lf 102266661453876) (lf 119309428007061) (lf 119309428007061)) (lf 1405154423445192728) (lf 140202699612319) (lf 3195163)) (node (node (lf 53328528793625) (lf 139654889193596) (lf 53328528793625) (lf 53328528793625)) (lf 11732412989545260630046) (lf 59930565173291) (lf 3539273)) (node (lf 31339370061863) (lf 129207314768067) (lf 140203907735759) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 10201636888) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 8707854109071898132676) (lf 13577312605488510795824)) (node (node (lf 5570207763) (lf 589841) (lf 5570207763) (lf 5570207763)) (lf 16174686381) (lf 52232909905947) (lf 17249050849)) (node (node (lf 102815008776339) (lf 12482838586) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399003) (lf 9445746396616225063072) (lf 3457321)) (node (lf 11476983971) (lf 111063963566275) (lf 7315742797) (lf 3318163))) (node (node (node (lf 1237127) (lf 15704342533) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 16040714443) (lf 9445818464107209818288)) (node (node (lf 99516339626131) (lf 17046683665) (lf 99516339626131) (lf 99516339626131)) (lf 33538930286613) (lf 123709890977949) (lf 3482023)) (node (node (lf 12684861595) (lf 17046683720) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 1603340847549022244) (lf 3408183)) (node (lf 810742502000967812) (lf 56630151028807) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 1679505) (lf 12080701492) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 123709085573325) (lf 16711884985)) (node (node (lf 10671546515) (lf 100066832859176) (lf 10671546515) (lf 10671546515)) (lf 11437260579116744491030) (lf 15101321435) (lf 3260687)) (node (node (lf 4228112407) (lf 16644882534) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 132506789404841) (lf 3350935)) (node (lf 127005338443943) (lf 12175256455500821782594) (lf 69826438324303) (lf 3457393))) (node (node (node (lf 1695879) (lf 16107233392) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 186922480205844) (lf 1720444884026638398)) (node (node (lf 7969822186296669536392) (lf 126455917625396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639145) (lf 1843297) (lf 3522845)) (node (lf 10805829789) (lf 17248526497) (lf 13355938164705535475754) (lf 3260747)) (node (lf 10920724719606218145828) (lf 5436448843) (lf 131407411994799) (lf 3441021)))) (node (node (node (node (lf 172037) (lf 12080685108) (lf 172037) (lf 172037)) (lf 10994736881380318609451) (lf 6376005711) (lf 132507192107217)) (node (node (lf 10403094675) (lf 15033171985) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 1558295504352788506) (lf 17248952545)) (node (node (lf 837756402579759250) (lf 128655343566906) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 811043) (lf 3309867)) (node (lf 2751766563) (lf 5167947843) (lf 7584194605) (lf 3473761))) (node (node (node (lf 79790579942186610048679940) (lf 2031621) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 8781650092566125297862) (lf 811059)) (node (node (lf 810733705035423876) (lf 100065759117336) (lf 810733705035423876) (lf 810733705035423876)) (lf 11363464596172608782356) (lf 139103322218653) (lf 3178761)) (node (node (lf 14832378013) (lf 131956025983066) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 1612349146651181094) (lf 3178809)) (node (lf 56627600613411) (lf 127007486173379) (lf 1135039063399170220) (lf 3391851))) (node (node (node (lf 918828892453732484) (lf 12483354682) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 1008921229322190992) (lf 208915598770236)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 17114603743) (lf 3227925)) (node (node (lf 10805829783) (lf 16644915306) (lf 10805829783) (lf 10805829783)) (lf 16980091053) (lf 131957033582760) (lf 3211591)) (node (lf 127005875298467) (lf 120410416455883) (lf 110620845065368920025317422) (lf 3391859))) (node (node (node (lf 927837191354318982) (lf 16912539772) (lf 927837191354318982) (lf 927837191354318982)) (lf 1071953480082866342) (lf 14564253847) (lf 17114710238)) (node (node (lf 32437673631771) (lf 138550545711156) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297257) (lf 1585320401457250336) (lf 3277089)) (node (lf 10805813401) (lf 140750106263712) (lf 130307900137643) (lf 3244369)) (node (lf 10920724719606218129416) (lf 7315529805) (lf 140203773452463) (lf 3359103))))) (node (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 15906480331) (lf 9372026984762097385646)) (node (node (lf 1187977) (lf 11274616849) (lf 1187977) (lf 1187977)) (lf 11216124826914795126800) (lf 14899789974) (lf 17249067257)) (node (node (lf 10404224882845128286226) (lf 123157516910646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280873) (lf 123709890961617) (lf 3178789)) (node (lf 2617548835) (lf 6644342851) (lf 129758144315562) (lf 3490133))) (node (node (node (lf 1351813) (lf 589829) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 7449862223) (lf 132507057856721)) (node (node (lf 3556941843) (lf 15704662122) (lf 3556941843) (lf 3556941843)) (lf 3691405331) (lf 122060556427466) (lf 3219847)) (node (node (lf 4093878299) (lf 14630469704) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 7181459491) (lf 3375413)) (node (lf 3557138469) (lf 598085) (lf 110016824881924623630434348) (lf 3424613))) (node (node (node (lf 368657) (lf 17046741118) (lf 368657) (lf 368657)) (lf 7315365933) (lf 53331750395977) (lf 2072757)) (node (node (lf 10256632915856606773254) (lf 126454038577176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 846777897163456660) (lf 1826911) (lf 3244301)) (node (node (lf 2214846491) (lf 128657893703776) (lf 2214846491) (lf 2214846491)) (lf 12685107381) (lf 131407143297191) (lf 3473723)) (node (lf 56628540203047) (lf 1477224663142154308) (lf 62129856929839) (lf 3342701))) (node (node (node (lf 647199) (lf 15033171975) (lf 647199) (lf 647199)) (lf 3154468903) (lf 679955) (lf 1153060608667254972)) (node (node (lf 10330428900450345598984) (lf 138549740404776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772813337) (lf 17114587355) (lf 3490073)) (node (node (lf 999887088878043286) (lf 139654083887216) (lf 999887088878043286) (lf 999887088878043286)) (lf 69823216705567) (lf 61030211084363) (lf 3424585)) (node (lf 1384489) (lf 120410416439491) (lf 140203907735783) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 1089553) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 1204243) (lf 12214255633) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 136904298930329) (lf 17249050873)) (node (node (lf 102814874558611) (lf 16644489270) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 9445746397716005191840) (lf 3375401)) (node (lf 87650737709102135901454371) (lf 13356277955) (lf 68727060930667) (lf 3440987))) (node (node (node (lf 319495) (lf 15033475168) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 3557007381) (lf 2031761) (lf 3557007381) (lf 3557007381)) (lf 33538661834789) (lf 122060489179290) (lf 3350935)) (node (node (lf 10478020867438799962132) (lf 16107044936) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 103366643761306) (lf 195720318304324) (lf 3506485)) (node (lf 99517413531813) (lf 13691822212) (lf 139104127639757) (lf 3359079))) (node (node (node (lf 9887797121271134814212) (lf 11274616839) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218155) (lf 101553310987325458780586000) (lf 17249018041)) (node (node (lf 100615985504407) (lf 138548666662936) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 69825364451407) (lf 3162383)) (node (node (lf 2080595991) (lf 139653010145376) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 1071984270166769830) (lf 3309885)) (node (lf 100616656707747) (lf 1477224663142137864) (lf 69826572574799) (lf 3375473))) (node (node (node (lf 1695889) (lf 15704342535) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 22817685572) (lf 210015244632126)) (node (node (lf 119307817394313) (lf 12080185396) (lf 119307817394313) (lf 119307817394313)) (lf 1405154423310975000) (lf 17114587343) (lf 3244315)) (node (lf 53328528777241) (lf 12685090993) (lf 61030076801099) (lf 3162443)) (node (lf 31338833174537) (lf 981897982156300482) (lf 140203907735727) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 11274616837) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831894059) (lf 1695823) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 1187912) (lf 1812127763) (lf 1812127763)) (lf 16174686377) (lf 1558297154224275530) (lf 141303956250849)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487963) (lf 843875) (lf 3522857)) (node (lf 93469629776035) (lf 1613893) (lf 7315742765) (lf 3375457))) (node (node (node (lf 1368199) (lf 15704563818) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 99516339658901) (lf 17046839422) (lf 99516339658901) (lf 99516339658901)) (lf 31339638464533) (lf 139103053766861) (lf 3514795)) (node (node (lf 14832345243) (lf 123159932829786) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 195720318058532) (lf 3424567)) (node (lf 810742502202318980) (lf 12027628456416746422278) (lf 1135039063399416012) (lf 3506535))) (node (node (node (lf 1417373) (lf 12214255623) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 132505178595533) (lf 1153058409375531192)) (node (node (lf 12282159251) (lf 102265856147496) (lf 12282159251) (lf 12282159251)) (lf 101717107859607) (lf 123710025195727) (lf 3293455)) (node (node (lf 6375596055) (lf 138553901154406) (lf 6375596055) (lf 6375596055)) (lf 12685058221) (lf 136904835915945) (lf 3547567)) (node (lf 127005875314855) (lf 12175328513094859710530) (lf 69826438324271) (lf 3482023))) (node (node (node (lf 1433759) (lf 2031623) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 22817570836) (lf 140754603065566)) (node (node (lf 7969822190145161576584) (lf 128654940913716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639129) (lf 193520556818512) (lf 3178785)) (node (lf 123705863954589) (lf 103366442483872) (lf 13355938164155175485482) (lf 3342667)) (node (lf 10920688686960707141640) (lf 5167996997) (lf 140203773485263) (lf 3473789)))) (node (node (node (node (lf 303109) (lf 12214255621) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 7449747535) (lf 132507192107185)) (node (node (lf 10403111059) (lf 15033573472) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 122610379350219) (lf 9482770506747171700960)) (node (node (lf 981871590655615122) (lf 131953878499386) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 7181492323) (lf 3178801)) (node (lf 3557072931) (lf 5167947843) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 79791760533807327459983364) (lf 2031749) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094042157) (lf 1712209) (lf 679987)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 1135030266232520908) (lf 3211529)) (node (node (lf 12684861589) (lf 16644784218) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 1612345298024710182) (lf 3309881)) (node (lf 30239724216359) (lf 15503777987) (lf 1957999) (lf 3441003))) (node (node (node (lf 253969) (lf 589831) (lf 253969) (lf 253969)) (lf 3288719403) (lf 1080978823360118928) (lf 25502392380)) (node (node (lf 18143619768341) (lf 126455112319016) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 15101321375) (lf 3211543)) (node (node (lf 14966595743) (lf 138554169589866) (lf 14966595743) (lf 14966595743)) (lf 16980091037) (lf 136355080093864) (lf 3227975)) (node (lf 127005875364007) (lf 129206509478091) (lf 132507192090855) (lf 3424627))) (node (node (node (lf 139273) (lf 17046683655) (lf 139273) (lf 139273)) (lf 1450033) (lf 14966907031) (lf 141304359002353)) (node (node (lf 32437539397651) (lf 139650057355316) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297241) (lf 1585320401457250336) (lf 3359011)) (node (lf 15100813469) (lf 140749837828256) (lf 131407411765419) (lf 3375445)) (node (lf 97318121824421) (lf 7315497029) (lf 9372026984762366017742) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd24b7c0d30909 0x25ce32d89718d66 0x1b424bac6d100d1 0xc03486a50fda) (w 0x25e60e281c712ef 0x19ba4bdc3e70729 0xd1c195497d86c6 0xfac27584a692ff)) (q (w 0x16c42d7805c9303 0x26163ff87329307 0x13c35087eb0d85 0x262605789878006) (w 0xfb42c3498b814e 0x1a863508002931b 0x14f24c7c6a3014e 0x1a9c36249918b82))) (q (q (w 0x1b444c9c04f0d8b 0x964203805c932b 0x1724cbc5830b12 0x1aec3bf4999896e) (w 0x267635280029337 0x14bc4cfc6b50f51 0x268e08d84a89343 0xcb24d2c7d70f69)) (q (w 0x101c25649a7843e 0x26ae34186769353 0x15ca3ddc7ff0f75 0x16224d6c5190b26) (w 0x155c2a649af8bbe 0x16342ba49b183a2 0x8bc2c449b38a32 0x1a9428d8002936b)))) (q (q (q (w 0x118c32049b78d4e 0x26ee28b85309373 0x1eba4dec3a70a65 0x270639389bf8ffe) (w 0xb940e182bf0a7e 0xce415d49c38536 0x1f2c38d49c5853a 0x271e23184728e37)) (q (w 0x200a3afc7e70ebd 0x1adc3b549c98fd2 0x206a4e5c3cb0ed7 0x7415f49cd857e) (w 0x1aec3a049cf803e 0x14ca4e8c31d0e83 0x139c24349d38a2e 0x275e2cc883893ab))) (q (q (w 0x1cb24ecc7ff0ff9 0x27643b149db933e 0x17241e7866f13bb 0x1fcc3c049df889a) (w 0x1cba4f1c76513c3 0x279e3c389e58f42 0x1f5c3c249e9857e 0x27b623989eb8f52)) (q (w 0x11cc4f7c6b70f0d 0x27ce1ae805c93e3 0x27d618582970419 0x12ba398c6b90e61) (w 0xa5c1c049f787da 0x27ee274848693f3 0x120a4fec2f105b5 0x1ac43d849ff898e))))) (q (q (q (q (w 0x1aec38781f89403 0x744e3470f8e66 0x75c16e47338042 0x1c9a501c2fd138f) (w 0x1fcc3f84a0593b2 0x28262f38678940f 0x282e010801d08ed 0x12ba506c2f905b5)) (q (w 0x1c52507c4e507d6 0xa5c1bf47158d6a 0x1aec3fe86709423 0x28561a6832a9427) (w 0x1bb2509ca130e4d 0x42436886ed8fda 0x109c33746d180d2 0x1fac3754a178ce2))) (q (q (w 0x28664e4866e8dd7 0x1b9a4e5c9cb100d 0x16d402e46e78f42 0x1e963f987a49437) (w 0x19144e64a1d8eca 0x120a4e6c01f003a 0x1fcc3944a1f89aa 0xd163a583448e53)) (q (w 0x1ff23a5c41f0cd9 0x27643cb4a219336 0x17ec33b4a238cda 0x1c42513c4ef144b) (w 0x172429e4a298f4a 0x145c29d4a2b8a2e 0x1e0a517c5c9145b 0x25c43954a3192e2)))) (q (q (q (w 0x286e2d98a1a9467 0x28d6010801f13a5 0x1ff435d87a30a65 0x28cc32f4a378cde) (w 0x28ee4ec87a29473 0x19b2389c7e90e25 0x1ae438b4a3d8bb2 0x1c5e08d83308d73)) (q (w 0x11da51fc5990cb5 0x273439786b70f0e 0x207c14d8021003a 0x2fc322881b141a) (w 0x273614d881a8d6f 0x277e010801b13bd 0x1e063c087f30f31 0x20c250eca1d079d))) (q (q (w 0x1ea45018a41946a 0xbac35a881f102e 0x282c40d878505ce 0x280e05f86b70c8a) (w 0x290e3d787ff0ec5 0x1abe03486af0db1 0x1d2a36cc30113f1 0x280c41e474b883a)) (q (w 0x280e2cc865c93f3 0xdb436a87cb0ea5 0x154c520475380d2 0x29164df87a29483) (w 0x14da510ca210cd9 0x26aa4ebca4113ae 0x7c4eb49ab8bc2 0x275e32188410042)))))) (q (q (q (q (q (w 0xb6a35bc6b71079 0x27643f74a41817e 0x19c4524c65b148f 0xb3424184c70b32) (w 0x2fc2468a41103e 0x20e417189f91026 0x1a1c34c8841108a 0xb3635b883d0d1e)) (q (w 0x195c4fc848d1025 0x1e1450549f985c6 0x27e44eb87a90d6a 0x27e60dc82dc93af) (w 0x292e35d87fd0ce9 0x20f435b82cd13ad 0x1ad43d48532859b 0x6e42a846b58f0a))) (q (q (w 0x1ea62f485488d6f 0x13ea3b4c7d70ed1 0xa5c1bc49d78f32 0x293e31d89bc949b) (w 0xdf24ccc4b91331 0x132449f4a5182ba 0xbac01d80e894a7 0x295e2f5863694ab)) (q (w 0xb623d4c3c10f51 0x76c2a54a5985ea 0xd7c4f94a5b8bd6 0x29760eb820c93e7) (w 0x1fbc35d87fd12f9 0x100c1d64a5f8cbe 0x1fac3b743ad8722 0x1b5c3ca87cc8edf)))) (q (q (q (w 0x11ba530c0690bba 0x29962978a6393d6 0x25cc3d34a67874e 0xe9c535c52f14d3) (w 0x29be05682bc94db 0x1a82538c5930cb5 0xe9c29746a18d46 0x29ce05684708d47)) (q (w 0x13a53ac6a3112d 0x163435146c38d86 0x29e605482bc94ef 0x15dc2ba83f907a9) (w 0x26564ca806894f7 0x1a9e35383a11339 0x14ba352c7ed0d49 0x29f628c899d8b1a))) (q (q (w 0x28661678a190e6d 0x14ba53fc5930cb9 0x2a0628c85950752 0x2a0e2328467130d) (w 0x14f2542c3a50a5d 0x174c29e4a878b7e 0x2a2e22686189513 0x1e9a546c44d0c1d)) (q (w 0x2a3e330897192e2 0x26e4239899b0fb5 0x25c453f499b88c6 0x2a46518866094ff) (w 0x1fd435987a70a61 0x2a562e9853a9527 0x1aec54bc7a30a61 0xe9c4f64a998ffa))))) (q (q (q (q (w 0xfc42574a9b8d46 0x2a7e28c8530953b 0x18d2550c1dd0aa1 0xbf416e4aa38d26) (w 0x2a9e2e1866c954b 0xafa554c3a708dd 0x6944e94aab834a 0x2abe199865e955b)) (q (w 0x1f6e35d87db0c81 0x71429e4ab18536 0x13542614ab38a2e 0x15602a8051098a) (w 0x26f2261c0d301ed 0x2ad60d282bb13b6 0x200c55bc7e90f65 0x1cde3f487369573))) (q (q (w 0x190429e8a010fb9 0x2aee14d8a018386 0x15455ec643115d 0x2afe22684f680ab) (w 0xafa560c1c30a79 0x162c2c04ac3815a 0x1acc401866c958b 0x154c31b46b38f66)) (q (w 0x2b1e0d289ba8f67 0x2b2630885bf0cf1 0x1e62565c5571111 0x13ec32f8acd940e) (w 0x2b46523866c959f 0x291c32f4ad38cb6 0x1aec3f78a3e95ab 0x1ffc3e74ad78ffa)))) (q (q (q (w 0x1ff630787fd0f9f 0x196a56cc9bf0fdd 0x18d2358c6b10fe2 0x196a56dc8a70bc2) (w 0x1aee3d786bb0fde 0xdfa56ec3390cbd 0x1a1c045808905f2 0x28e651c82ba95bf)) (q (w 0x2a76009811b1539 0x1e7a570c58f0cb5 0x1a0433d479f8f42 0x2b962df863495c7) (w 0x1b543e586fd02e1 0x1ed429d4ae780d2 0x1b4c03447b58fae 0x2ba62c68a9e8da7))) (q (q (w 0x27963c389e50579 0x185c575c7d70fa9 0x7442a54aed900a 0x2bc634d88ae95df) (w 0x164c31985df114d 0x2bce046808b0b16 0x190433689c90fbd 0x2bd628b85c91393)) (q (w 0x174c31a85a9114d 0x2bde046808b0b7e 0xf1a57cc3b10901 0xdda57dc44d074e) (w 0xe9c23b4afd8612 0x145c2cc86a295ff 0xefc06d84868d47 0x16643074b018026))))))) (q (q (q (q (q (q (w 0x2c1634486769607 0x1ada39dc7570e75 0x4ac27d46b78b7e 0x1d9e3f48766960f) (w 0x1aee2cc86bb145d 0x19da584cad70cdd 0x1a1c33d4b0b8d0e 0x1ed63da8804961b)) (q (w 0x1e9a372c7e90dc9 0x2a4c32d47a78fd2 0x27ae4f5852e961f 0x183c588c6b10fa1) (w 0x11bc4b987829627 0x1fa43c14973874e 0x25ce2cc89728f07 0x11ba58ac5f11615))) (q (q (w 0x1ad423749e393c6 0x2c5e14e82ba8d6b 0x2c123e4c7eb0f91 0x29142974b058bce) (w 0x26843f04a458a76 0x1b3e3f586ce9343 0x2542514ca2903f1 0x1f258cc5170a32)) (q (w 0x13c433d4b1b90f2 0xe9c4d089b8963b 0xa7414d89009343 0x2c861d386b4963f) (w 0x118c5544b23834a 0x2c962f786789553 0x1e1c4dc87a10fc5 0x1f763ee86408f0f)))) (q (q (q (w 0x26e61d3846314c9 0x1172532c51714cd 0x33c16d4a67881a 0x17042c7860e964f) (w 0x12f402e4b29889a 0x1ff44be4b2b8976 0x1e6c583865e8ffb 0x7741704b078fea)) (q (w 0xa8c1b1831e965b 0x2cc60eb8a58965f 0x1d6a599c1d705b1 0x16c2dc475b8fd6) (w 0x162c2c145b78b6e 0xca409a89968b73 0x281c3e84b358662 0x2ce63088b378cba))) (q (q (w 0x1eba59dc5170a79 0x4640b347af8f9e 0x5a427f47cf82f6 0x56c0988182967b) (w 0x2d06273867c967f 0xca25a1c4c70cd9 0x174c3364b45845e 0x2d262f8867c968f)) (q (w 0xca25a5ca470cb9 0x64c0da4b4d832a 0x27409980ba969f 0x2d4e116832896a3) (w 0x1c825aac1d50a99 0x1b16142804f0d8a 0xdf2352c6a50005 0x2cdc3074b5782fe))))) (q (q (q (q (w 0x1f5c3ea8b0296b3 0x1f543eb879c96b7 0x18c420686368f3b 0x142e28586388fab) (w 0x19225aec58f0cb9 0x1fc45014b5f868e 0x18ec29747f18fe6 0x13c3ca86ca96c3)) (q (w 0x2d8e2cc8a8a8d97 0xdac5b2c4cd0ce1 0x9bc13682ce96cf 0x2dae1a0865e96d3) (w 0x1a226ec4dd0cf5 0x89c19446cf8d9e 0x16ac2d6805c96db 0x2dc622d851096df))) (q (q (w 0xdea5b9c1630655 0x1fcc3de4b758262 0x1cae3f4872a8f7b 0x16023e0c7d70f81) (w 0x18e25bbc3eb0be6 0xe02217c631085e 0xf042a84b7982fa 0x2df61f584a696f7)) (q (w 0x2d421d6c0290759 0x22459f4b51804a 0x6ce01381b2967f 0x6d20d8c0270361) (w 0xa41d741b5804e 0x78e01b81e2875f 0x6da0f2c03703c9 0x9405e41b7804e)))) (q (q (q (w 0x78601b81e0817b 0x60a06dc03501b5 0xcc02041838112 0xa6604582988083) (w 0x2e205dc0250175 0x23422f40b9804a 0x1176046845c88bf 0xeaa021c0330085)) (q (w 0xe41e140298052 0xf0e04684608757 0x2d3a230c08d14cd 0x740584a678496) (w 0x114604284508163 0xf2229c08508a5 0x6c01f403d8036 0x113e042844e807f))) (q (q (w 0xeda1dcc0310771 0xbc0e543b78062 0x72601781c88397 0x6a2063c02d018d) (w 0x20c14241a9803e 0x5ce0408172850b 0xa220b8c08102e1 0x20c14342898106)) (q (w 0x31601680c4850f 0x2c02593c2f7164d 0xbc4bc4b01801e 0x291628b8a4492f3) (w 0x2682587c599161d 0x1aa40014b4f8a32 0x1aae35580028d53 0x13a001c6ad0005)))))) (q (q (q (q (q (w 0x1b1c02746ad8d92 0x13e366804e8d8f 0x1a2364c6d500d1 0x1b6c04c40698dae) (w 0x1b36379812e8133 0x63a097c6f5025d 0x1c140c746d58dfe 0x1b6e380818e8daf)) (q (w 0xe320c7c703031d 0x1f84320438d8eb2 0x1bd63ef86408de7 0x190237fc7e30c81) (w 0x1f5c0c746418fca 0x1c063d08790831f 0x1d22374c7570dd1 0x1d5c04c47038eae))) (q (q (w 0x4be3ab812e8133 0x1e2a36bc7570dad 0x1ffc36a47058ffe 0x1d0e3f987428dab) (w 0xe323a4c7f30f19 0x1fcc3ee438d8fe6 0x1b6e3f486da8eaf 0x1c2237ac7e90de9)) (q (w 0x1fac3a847098fd6 0x1c663f687188ea3 0x1b723acc7ed0ee1 0x1f9c37046dd8fce) (w 0x1aa63f386a88dc3 0x1aaa3b8c7cb0ee9 0x1f2c35646ab8f96 0x1b263e586c88d5b)))) (q (q (q (w 0x1a2360c7950d81 0x1d5400140698f2a 0x13e3aa804e8007 0x5a01ac035002d) (w 0xcc00b407580ea 0xde01b80168067 0x5a01cc039002d 0x1cc00b407180e2)) (q (w 0x1d56432801680e7 0x5a3bac85d002d 0x21b400b478b90a2 0x1e4642680168f1b) (w 0x5a3cac855002d 0x21c400b47a190c2 0x1f5e44080168f97 0x5a3eec879002d))) (q (q (w 0x21f400b47df90d2 0x1f8e42c80168fc3 0x1f200bc875002d 0x3403e400b8016) (w 0x3e007807c801b 0xf203ec80d00f9 0xac01f403d8056 0xf603f803c807f)) (q (w 0x10201fc07f007d 0x8c02140418046 0x1f960138a668087 0x1f2019c0230065) (w 0x20ac3aa407d9022 0x1dd641287748eab 0x1e323c5c8190f15 0x20543c8478d9066))))) (q (q (q (q (w 0x1e5640e87948f23 0x1f2a3d0c8290f41 0x211c3eb47cb906e 0x1f7641f87dc8faf) (w 0x1f823efc82f0fbd 0x20843f147e19086 0x5e41d80168fc7 0x16223f3c1a31375)) (q (w 0xe523f4c581049e 0x6944e247eb87da 0x16043f485bc8fdb 0xe401b85508fe7) (w 0x203602c811c8fff 0x1fb4408ca330cb9 0x160a412c3390b32 0xa64129882b8492))) (q (q (w 0x213606b82da84a7 0x2394490882511f5 0x63e0c7873890a3 0x19c2021c0870085) (w 0x164c4ad485586c6 0x146429748598b32 0x2c642c9852e90bb 0x21960b1811c90c3)) (q (w 0x2582434c5c10ae5 0x147c544486d8b26 0xe401a848490e3 0x21e65b7858090eb) (w 0x21f61178b6f0b05 0x243c490885512d5 0x299e0ed85509103 0x2a2613c827b032d)))) (q (q (q (w 0x47a5bfc15f0305 0x164c4854b8182c6 0x112c22289949707 0x13dc0b7816d088b) (w 0x22b44b188cd09f6 0x2e1641e894b10ee 0xb3a5c3c22f1669 0x1d641eb4b898546)) (q (w 0x2e3628e89769717 0x11c45c7c7830f1d 0x5c409181290932 0x13ec3a586c90dfa) (w 0x5c25c8c46309ee 0x2b435081030dee 0x126427d8093024a 0x2e4e238851b0a3a))) (q (q (w 0x1e0c37a87490f3e 0x2e564018801100e 0x2e325cbc0ad1555 0x145c5004b8d8a36) (w 0x2e6e1d4846e9733 0x29c19a86a10d86 0x2c5c28d851d015e 0x27843948757057e)) (q (w 0x1dc437e4b9d853a 0x1bf23b8c17107ae 0x20025cfc1710d5a 0x1b4a5d0c8550eae) (w 0xa743ab4ba38dc2 0x2c0068754974b 0x13fa44dc89b001e 0xf3227fc0850102)))))))) (q (q (q (q (q (q (q (w 0xd944ca4ba7889a 0x10ac22e4ba986ce 0x2eb6400866c9757 0x272628f85d31391) (w 0xf1a5d7c36305a1 0x288c55f4bb1887e 0x70c4384bb38b92 0xcd40d082ba976b)) (q (w 0x2ee606982da976f 0x14025ddc44709ed 0x34c2414bbd82e2 0x10dc59384f2977f) (w 0x2f0e14a86349783 0x2f16450886b1329 0x1f1a5e3c3850771 0x264a3e3c5a7009e))) (q (q (w 0x2f26299897507fe 0x22e25e5c46b0d51 0x190c4724bcd815a 0x2afc4654bcf91ce) (w 0x14cc23682be97a3 0x119423386a097a7 0x13245c986f497ab 0x20f443b893f08c6)) (q (w 0x1e0c3a4879f0c86 0xa744018801100e 0x2b44f48a729727 0xc5415e49e985d6) (w 0x1e2438287310932 0xbac0568a730efe 0xb6a5ebc463053a 0x2f6e0698bd985ee)))) (q (q (q (w 0x22045eb8bdd919a 0x2f7e33883110c86 0x2f7c5f0c643127d 0x66c0d08a8297bf) (w 0x2f962e4897c97c7 0x2e4c5ef84c917c1 0x21ec14e8b949727 0x2e5626484631082)) (q (w 0x233c5efc2f91771 0x19c442a8bd71222 0x25044b484c9172a 0x11b42994b939726) (w 0x2f9e15f8b958c76 0x2f3a5dbc29d176d 0x6945ce4b939726 0x2f3e321896a973b))) (q (q (w 0x25325c9cb9312da 0x15225f4cb930c86 0x2fa44a54beb8bbe 0xe9c4774b939726) (w 0x190c47d4be988de 0x2e4e5c98bed91fa 0x14da368c2690da1 0x29440504bef834a)) (q (w 0x88411287ff0016 0x128c1f583ed0492 0x198c4cc85810b06 0x2b1c2ed8bc897e3) (w 0x183a5e4c1a50a2e 0x15425f9c59b0896 0xec1e74bf5877e 0x3c005803697ef))))) (q (q (q (q (w 0xcdc05782bc97f3 0x8942c14bfb853a 0x119429286f497fb 0x183c14084448a4b) (w 0x53c1684bff8c22 0x300e0568afe9803 0x301618682f91179 0x86a603c3a70a6d)) (q (w 0x1d2c27b4c098a4a 0xc7c368831c9817 0x2e8c06246d18e86 0x1cd25d1c2d116d2) (w 0x21dc4568ba30da2 0xa745fd82bd014e 0x2e8c04b831e8da3 0x1c9c4c2874105a2))) (q (q (w 0xa7443b88ad0da2 0x11941ce846e8da3 0x1b0c1d48476873b 0xea43614c0d8d9e) (w 0xc92607c47717aa 0x1bc4369810904d2 0x2e72608c6ab0d52 0x20043d3872b17ce)) (q (w 0x21dc41e829d1006 0x2e545ce4c13915a 0x22b443b883d0f4a 0x99413681f4982b) (w 0x111c4c98975182f 0xec449883a7078e 0x2e8c48780d3090e 0x305438887350eca)))) (q (q (q (w 0xafc05380ad119a 0x20f414e8bfb176e 0x11ba60ac8ad10ee 0x243a527c3a7149e) (w 0x293c4984c19977e 0x1cb44cf872f13de 0x131c26584cd182a 0x69460986710cde)) (q (w 0x306e0568bdc982b 0x38a60ec29d057e 0x27a40b78467018e 0x2b436986e1181a) (w 0x2b1c0e581f4983f 0xc8c11b82130476 0xcd44cc84a901f6 0x2f6c4668c1f046a))) (q (q (w 0x1c543a089ef0dce 0x1cb4393872f133e 0x132c034870d183a 0x20fc41e829d098e) (w 0x243c4568877115e 0x8ee60e890e846f 0x7f2563c51912b9 0x13401f84510c1a)) (q (w 0x303460f8a4f09ee 0xfe36787790d7a 0x72c2ee828303e9 0x1f6c28c851d0a2e) (w 0x183610983228397 0x119423381090d52 0xfc02583350396 0x243c41e829d1836)))))) (q (q (q (q (q (w 0x1a43e6870d0da6 0x22b443b89750dda 0x27bc373879f0e82 0x1c9c397899f0e2a) (w 0x19b4249823b0e5a 0xfe0d28c13046e 0xa5405e82f706f1 0x199c25c899917e2)) (q (w 0x16a42c083e513e6 0x17544aa896312ba 0x16fc01f8a3d0b9e 0x69460982370cda) (w 0xd9448788af107e 0xfe60a836706c6 0x72e03f808303f9 0xfe321803f11c9))) (q (q (w 0x2fe211bc3a708e5 0x243a11dc1dd0782 0xb94386c2eb17ba 0x239401f86430f9b) (w 0x42418f403f8c86 0x2a5e3ed8a9697e3 0xfe5c9803f179d 0xd8c5e7cbb91221)) (q (w 0x6ec2658c109827 0xb3c338866f16ce 0x30464c2874113b2 0x30443d1872717a5) (w 0x119c6098bb91222 0x21ec14e863b08ca 0xcdc18688411162 0x2f4e24988e712d2)))) (q (q (q (w 0x19c44ffc0bf13fd 0x304639a880105a2 0x12345ef8911173a 0x21ec14e8bd31826) (w 0x25a418688411162 0x30444884b9d91ce 0xc342468c1317be 0x2f4e4b4829d0e52)) (q (w 0x6945e98b9d162d 0x34c4884b9d91ce 0x131c24684831822 0x1c9c39489d90ce2) (w 0xb945ef891097a7 0x2e764738b9d12d2 0x152c609c1950461 0x1aa41ce86c2982b))) (q (q (w 0xdea60dc6cf0da6 0xbe4265874b167a 0xd8c1b28911181a 0x2104458887b06ce) (w 0x7cc01d8932967b 0x132c606826504da 0x2cf4338866f099a 0x1c544ec89ef0f3e)) (q (w 0xafc39687270e5e 0x2104458887b053a 0xcdc19980ad05d6 0x293a0f9c1a5066a) (w 0x1cbc4f7872d133e 0xdfc13f81f484db 0x6e405f80e302d2 0x244417c82d905b6))))) (q (q (q (q (w 0x31a59ec2eb06c6 0x119c4f440c7812e 0x30760a9816f0212 0x1bb460e8a551265) (w 0x54c13484cb12ea 0xc7c18e86710cde 0x1c54458887b167a 0x1c9c4ec87410e5a)) (q (w 0x7cc15e872f0dce 0xa74175849312d2 0x119c35241f3815a 0x30765398b3d88ca) (w 0x2e7446781a503e5 0x2e4c01f88e712da 0x2534321894a807f 0x14744db403f807e))) (q (q (w 0x14cc15486a683e7 0x1a92353c1f30fb6 0x2ac05286c3073a 0x2e4e1d383ca936f) (w 0x1a9a5cec1c311d5 0x170c47c46a7972a 0xaac3504c1f91ee 0xfe01f8bec9843)) (q (w 0x306c5f6c4cb1815 0x29c43b88ad1817 0x2edc4e782bd0336 0xa7419c8b1717f6) (w 0x1cac3c1836506ce 0x1e7c3f789d90fea 0x5c2611cadd0ff2 0x94437b83610242)))) (q (q (q (w 0x107c1bd837f0d9e 0x13ec33684f702d2 0xd8c3868c22883f 0x302a612c8e51296) (w 0x1fb2613c8831096 0x2b743fa8c298e56 0x223c35389749857 0x1e9c3f78bdf10ae)) (q (w 0x2e5437a46a78fea 0x29c3534c2d83e6 0xd9c14e81a50582 0x1fd4395836506c6) (w 0x27643fc879f17da 0x29c61646a78fde 0x212c4ba81a50582 0x282c5f686a71106))) (q (q (w 0xd941b3829d0672 0x1fd439587830f4e 0x1fe43cf87ef13b2 0x1a9e61582eb15ba) (w 0x30b62d285a3130d 0x27640cf81a71815 0x2c5c5fd82bd014e 0x221c1b28367053a)) (q (w 0x2cf2617c84f102e 0x2b453982c1033e 0x1b3c4ba873d05da 0x205c443829d17da) (w 0x1a9c6178c31909e 0x1e0c39589d90f3e 0x2b743fa87ef0ff2 0xd941b183670672))))))) (q (q (q (q (q (q (w 0x1cc43fd8adc8d4f 0x231405682bd185f 0x30ce14e833917be 0xbac61acbdf1189) (w 0x1a9c46e89071866 0x1a9e01f8363184a 0x309623380a708e1 0x11c4619c19b1679)) (q (w 0x30de08480af0582 0x22b44ba86ed184a 0xa7419c8a0b10ee 0x2b743fa872b0f06) (w 0xaf405381089873 0x30e261dc29d17f6 0x132c26688e50926 0x34c42b86a89873))) (q (q (w 0x86c60884830a4a 0x1bc4613871b091a 0x30ec0cd80ad0dde 0x2c5c5fd8bb7057a) (w 0x9a43958493053a 0x19c426684c70cde 0x2efa377c783184a 0x1bc461b471b891a)) (q (w 0xb02613c6c912ea 0x30f60d28c37815e 0x223c36486f10212 0x3094249871b10ae) (w 0x220c4258c26987f 0x1bbc17282eb187e 0x9a43958493053a 0x132c26684c70cde)))) (q (q (q (w 0x1bbe3c18c250ce2 0xb0423881891679 0x25d43788109015e 0x1bbc443884f0d92) (w 0x281c2498a0b184a 0x1e7c3fa872b0f06 0xc74134831f0ff2 0x19bc19c829d0e82)) (q (w 0x276433884cb099a 0x9a461c8add0fde 0xc7c18e866f0ce2 0x2b743f7874113b2) (w 0xc7a377c29d0672 0x1fbc39587411876 0x1c9a505c29d0fea 0x282c56e49d193a2))) (q (q (w 0x282e19c86c90de2 0x2004613ca0715b9 0x282e5058a171877 0x42461fc0a70581) (w 0x15c410d804b0342 0x1d0418f831d031a 0x1fd43f7872b0dea 0x30d4483418d853a)) (q (w 0x282c2b8c2e505d6 0x237444e88670926 0x30a43a24a0b9296 0xce4134831d186b) (w 0x30ec3374c41853a 0x237450585711882 0x30d418f4a0b9296 0x30d614e833902a6))))) (q (q (q (q (w 0x30d43388c291005 0x23744a58a0b0ae2 0x15c601f86a70dde 0x244c4b58bdf11a1) (w 0x23a461582e505d6 0x4222b8c03f0ae2 0x1b9c07246a78de2 0x34c07a46ef8e5e)) (q (w 0x30a61f2845c9417 0x1c322b6c56d0435 0x174c4aa470d86c6 0x30ee0d282c0986b) (w 0x31064c98bed12e9 0x1f72621c48d1821 0x343c54c45801a 0x53c04b8108988f))) (q (q (w 0x10841c58976812f 0x13c4248002829f 0x19c2424c3d70eee 0x2b743f789d914a6) (w 0x2b7452386709893 0xfa625c4c9148f 0x62c0a74c4d9856 0x118c05386f5092e)) (q (w 0x276458b82bd0cda 0x1fd43f7872b0e0a 0x312c56e836706ca 0x205c42788db0992) (w 0xce462688dd110e 0x53e2b8829d007e 0xf5c0b883f509f9 0x1abc36487770dfa)))) (q (q (q (w 0x10842b7838b0202 0x1e7c24b84990cda 0x1fe437a870513b2 0x132456e87f50fde) (w 0x24fc43b88ad08c6 0x62e1b28367053a 0x107c58bc4c70e35 0x218c44c89051186)) (q (w 0x13dc1fd877090c7 0x4041fdc46f09f6 0x1264210856f0716 0xa7423186f5092e) (w 0x19b4264878306ce 0x27643cf88630992 0x1fd43f787f90e0a 0xc4432c818b15ba))) (q (q (w 0x15c401f836506ce 0x53c17582e505c6 0x10840828b8c8317 0x276424b84990cda) (w 0x1fd43f786f50e0a 0x231458b846315ba 0x227449b89071296 0xd940c58867105a)) (q (w 0x15c414e803f06ce 0x62e0a782eb05ca 0x230c3b8cb17148d 0x218e6258905127e) (w 0x241c4a587711189 0xb94175818b10c6 0x62e0a78571007e 0xb8c2318a73083d)))))) (q (q (q (q (q (w 0x1e0c4ec879f0992 0xd943fa87ef0ff2 0x236c6258add06ce 0x62c46e8887109e) (w 0xc4401f8659029e 0x149c350414f8ae2 0x5c420c86f707f6 0x40c1c584fb09ee)) (q (w 0x125c24c8101020a 0x244c4b588d1162e 0x118c17282eb0dea 0x21144a7829d1856) (w 0x1fd43c1894310fe 0x1fe43cf87ef0e0a 0x15c40a788e915ba 0x168c4c9414f807e))) (q (q (w 0x2a0c237418b92ea 0x293c1d385a3033a 0x1bdc1fe8bbc87f7 0x107e5f686cf1882) (w 0x160431787a91851 0xa541478c148a4f 0x23dc47c85530b06 0x16fc2ea85cf11ea)) (q (w 0x1e5c4ec866d147a 0x264c4ba84cb09f6 0xdec1bc81690b46 0xccc19d833d0b16) (w 0x206c188865f0cb6 0xd941b3888b10a6 0x15c61b188eb05f2 0x14d23b8cbdf1175)))) (q (q (q (w 0x2944db81f3033a 0x264c3678c0d0752 0x264c2d180a592ea 0x214c44589751036) (w 0x26de52788ee90c7 0x31c07141a38346 0xcf4055816f025e 0xd8c0d18863182b)) (q (w 0xd9c44586d30dc2 0x1dc45f6885306ca 0x1e0c37289d90f3e 0x1fbc3fc87fb0f4e) (w 0xd8c47585710fea 0xfec4774c2991a6 0x30443d289e107f7 0x2f7c24688eb0546))) (q (q (w 0x222c429881b11a6 0x197c19e833b0cb6 0x149a620c8bb1852 0x23d447b88f90aa6) (w 0x16fc2ed85d70ba2 0x214c40d83fa8a4f 0x1e9c3c183fb9116 0x25d4293866f1006)) (q (w 0x214c40d85a31326 0x197c19e833b1116 0x132c266865b0b16 0x149c0c54c4d91e6) (w 0x162c44588531036 0x62e47984cb099a 0x234c47d8c291899 0x343ca452791e6))))) (q (q (q (q (w 0x313e446800b001e 0x13ec0b482f906f5 0x6ec5ea847098a3 0xa8c1688b8901be) (w 0xff43618c5111d6 0x1cdc3cf84fb09ee 0x19c440188070f06 0xcec19e8c410a4e)) (q (w 0x206c32f865b0666 0x23ec614888b10a6 0x304206fc8f311a6 0x1c6c24688eb0546) (w 0x152423e82da8a4f 0x23d447c85530cae 0xbe42df85db0ba2 0x214c40d80a51883))) (q (q (w 0x1334469818b1116 0x68c60a80a591e6 0xb2462086d30dc2 0x1334445885311a6) (w 0xe642374c1591e6 0x1b4c59e86a911de 0x2da406081bb12ea 0x23ac15182d11712)) (q (w 0x133429388bb182a 0x19bc3388a17098e 0x1e0c372873713b2 0x1fbc3fd8a070f4e) (w 0x23ec61480df0fea 0x222c429881b11a6 0x100422e40df91e6 0x3056317858116d3)))) (q (q (q (w 0x23ea614cb170ce1 0xcf40c547718ee2 0x62e32f865b0676 0x1cdc16a81eb136d) (w 0x62c3fa87a70f06 0x131c2468483017e 0x22ec47d866f0ce2 0x1dc447583630546)) (q (w 0xfea0c5c0df11a6 0x197c32d833b067a 0x20043d38783140e 0x62e469818b1006) (w 0x23ec2b88c4d0ce1 0x1b6a0f5c8d311e6 0x31c07081f103de 0x18ec31f8b3d0636))) (q (q (w 0x2ac0b78471025e 0x206c0d18863067a 0x1b943c187a705d2 0xd9436986e112ea) (w 0x2fb442983671116 0x11442cc853081c3 0x18ec59e83a7033a 0x5bc23884770a02)) (q (w 0x2943bc804d0156 0x31040d189750d9e 0x3843378671099a 0x1e9c3c1879f17da) (w 0x7ac3fa87f90ff6 0x23cc44588531036 0x37c0c582e911d6 0x3142026c8fb11a6))))))))) (q (q (q (q (q (q (q (q (w 0x197c2b88c4d0666 0x20044038a070f3e 0x62c17488eb009a 0x23cc46980df11f6) (w 0x10845c686f4809b 0x126424b81050632 0x2963fa87ef0e0a 0x25d4382879717d9)) (q (w 0xcf418a89930932 0x196c32f82470b46 0x19b41b38365014a 0x222c429881b0ce2) (w 0x23c423188f30992 0xf5c20c84f6814b 0x1bd43bb838b0ad6 0xfe419e8317009e))) (q (q (w 0x197c24c8497048e 0x281c3a4879f0cb6 0x2944018801100e 0x13447884c908c6) (w 0x136445881b11e6 0xcec052c5a50cb9 0xcec1fe899481bf 0x197c32d84f717da)) (q (w 0x386338836506ce 0x1f9a097c2a3175d 0x13447f418b8b4a 0x25d201fc14f007e) (w 0x2ef2026c36706ca 0x8442c1414f888a 0xafc0cd8c0a8347 0x27843948c25176e)))) (q (q (q (w 0x2fcc4c941eb853a 0x3ec30641ef907a 0x26644f484a9167a 0xa7411a83350342) (w 0x1f4c33581ee83e3 0x21dc026874503e2 0x132c41e883f115e 0x1b9c07141ef898e)) (q (w 0x2fec366872f018e 0xb240f7833702de 0x1b4c37080ad05d6 0x132c266836510ee) (w 0x29cc61982be818f 0x31c071c7830e56 0x21dc026869312c6 0x132c14e8969107a))) (q (q (w 0x1e6a063c0ad05d6 0x1fc28080e90dca 0x30320f7c0850102 0x69415f872f13de) (w 0x2b40f7883d053a 0xc7218ac87705d6 0x48419b89830346 0xa742e1895d062a)) (q (w 0x132c4ba81f10b7e 0x22bc43b8745099a 0x2b40f7883d107e 0x306a0d1c4c705d6) (w 0x2edc5fd82bf0336 0x68c3c1872b184a 0x68e34989630ba2 0x19bc4b4883d10ee))))) (q (q (q (q (w 0xa7405681ef018e 0x31e17584cb099a 0x7c614e833714f1 0x1e6a063c0c711c9) (w 0x2b406e8b8501c6 0x38e43b883d05d6 0x84c191804b0211 0x1c9c2338b3d0e82)) (q (w 0xcd40d08bb713d2 0x173c02686ed01c6 0x20f443b869312c6 0xa7405681ef12d2) (w 0x19c41b283670cda 0x2f7406388e505d6 0x2e8a063c493007e 0x1e6c3c18737184a))) (q (q (w 0x111437b81710a02 0x258c2e880e38d9e 0x1b4419b83350d26 0x243c1b182e512fa) (w 0xa744b4883d10ee 0x22b426584cd0926 0xd8c0d1897c8343 0x25a441e8877121e)) (q (w 0x133414e80ad03de 0x23940d082eb0996 0xfc18880c71102 0xe1c1fb83d6818f) (w 0x1bd43a4846f092e 0x2e443cd87990f06 0x173c026875908c6 0x22b43498963154e)))) (q (q (q (w 0xa744b4893f10ee 0x19c41b283670cda 0x19c45eb893e8343 0x31c52988e50342) (w 0x1e4c26940c7807e 0x31c4a541a18d92 0xac5d3885e818f 0x2f1c1e741a38062)) (q (w 0xb620f7c03b079a 0x6940fc431583b2 0x12b20fcc02b005e 0xec1e5431782c6) (w 0xcd608084988633 0xe2e401872b172d 0x201c3cf8abf1261 0x306a1fdc69312c6))) (q (q (w 0xb3c0dd81bf184a 0x1cdc3c1829d06c6 0x13343958bfb176e 0x2f6c48744198996) (w 0x22b443b883d0832 0x200c1fd838b119a 0x31c14e88e512d2 0x252c47287cd007e)) (q (w 0x19c41348c38818f 0x276418f831d0cde 0x312456e87ef0e82 0x239419c829d1846) (w 0x31c47287cd1296 0xbe43478910818f 0xc5e18b84a68717 0x12b21fdc43107e1)))))) (q (q (q (q (q (w 0x2edc4c9445190ca 0x2afa269c2eb03e2 0xe8c5fb456b8f36 0x1cac3b384d30ae3) (w 0x173c026856b09a7 0x15c22b5c44d0cda 0x5bc0f589930eca 0x1f4c30b82830a02)) (q (w 0x113405682eb0f36 0xa7455541eb89a6 0x233a269c0ad05d6 0xe2c499856b1772) (w 0x21ec33888551222 0x1a644b288411162 0x24cc22681ea8717 0x21ec1b2866b009a))) (q (q (w 0x1a644b288411162 0x134a0f5c4cb099a 0x11340f787650e52 0x172435787611266) (w 0x21ec0f5866f0ba2 0x133434c89651162 0x2fec07141eb8996 0x25f45e985d1176e)) (q (w 0x2c5c488836305ca 0x133426581eb119e 0x22c443d829d0716 0x38e34c89651082) (w 0x201c3cf8abf1265 0xe8c5f18a7283d7 0x2b40f88bf7057e 0x10621c5c29d05d6)))) (q (q (q (w 0x233c58b891105ca 0x7ac499844d0716 0x200c3c1872b0ece 0x2104458887b01c6) (w 0xfc347869912ca 0x1a3c47340e3818e 0x38e063803f01c6 0x11120f5c3391405)) (q (w 0x2b3427b438b810a 0x7c160441995ba 0x1684308401f803a 0x1ed451e44458506) (w 0x30aa269c5d9076a 0x2b9c27d456b85d6 0x30f41b2836717da 0xa7419c87f50e56))) (q (q (w 0x1e7c27f87ef13b2 0x215a2b8cadd0ff2 0xd8c2b8884b1772 0x15c61b1856b180a) (w 0x232a306ca330579 0x53a368c90d0e36 0x1cac00f87f90f3e 0xd9436486fd0fea)) (q (w 0xce41b380af0996 0x11ba0a7c29d15ba 0x2cf435486f5070e 0x424191814f0426) (w 0x1bb461d80a7015e 0xd941b3804d0da6 0x1fbc3a087830996 0x2b743fa872b003e))))) (q (q (q (q (w 0x1324368829d0672 0x223a0a7c363098e 0x215a109c8830e36 0x53c42583878e36) (w 0x15c4263856b0426 0x29ba0a7c3630d32 0x66c61b457185d6 0x6342338b3d0212)) (q (w 0x1b244ba871d0de2 0x1fd4395801f00d2 0x1d0418e8269063e 0xe1a0c6c29d0fde) (w 0xb4017884b05aa 0x12341728c10870f 0xe1c0c688830426 0x281c39b89d90cde))) (q (q (w 0x132c56e87f50fde 0x15ac52384c7099a 0x53c6258339053a 0x53e07180c7007e) (w 0xce4109c7f11001 0x15ae55f88d8870f 0x22e40568c310579 0x238c2b584c70e36)) (q (w 0xd8c1b288d50d32 0x4222b5c29d06ce 0x10142628121184a 0x236c07d84a9095e) (w 0x9a426389750dda 0x19c450b866f02a6 0x15ac625831f063a 0x1cac3a089d90f3e)))) (q (q (q (w 0x1fd43f787f90f06 0x53c443884f15ba 0xfc07186590672 0x7ca071c0c7053a) (w 0x1bd40a7c1a5187e 0x15c45dc88c48ad7 0xce446e829d185e 0x241c01f868f129a)) (q (w 0xbe407180c706c6 0x31c0718363120e 0x84e10986708dc3 0x25d40c684630ad5) (w 0x1cac3a0831f02a6 0x17440f587f50fde 0xe1c3388a170cde 0x219c14e89490dc2))) (q (q (w 0xce446e889d105a 0xfc063868f129a 0xfc063869901c6 0x24604880c4818f) (w 0x183a071c46308dd 0x25aa0c6c44b07fe 0xfc4b6868f018e 0x118c24b43ff818e)) (q (w 0x15ae56684fc8897 0x2fbc370c3a71269 0x166432e87f50f4e 0xce44b5869912ce) (w 0xfc06388e907fe 0x148c0de853c818f 0x148e06388fa87ff 0x148a372caed0cdd))))))) (q (q (q (q (q (q (w 0x31c01f88fd0d1e 0x1bf62d0865c8def 0x2eec361471b8676 0x2afa3b8c79b160e) (w 0x23bc51f87f90f3e 0x31c47986f711f2 0x1ed619e865e8f27 0x1b0c3e6c59f0cb5)) (q (w 0x1fda38dc71b0f6a 0x19ac367871b16b6 0x222c429881b06ca 0x1f9e22684cb099a) (w 0xa062e882810dc9 0x7b411585b90c31 0x33416a8c4f0f2a 0xefc1e080bf01a2))) (q (q (w 0x23ac24084830546 0x22ec6148527091a 0x172447b88f503de 0x276433785bf0b86) (w 0x281c39b876715d6 0x1d843fa87f70fde 0xa0436786af0e36 0x132c477844d0fce)) (q (w 0x23e43c984c7099a 0x214c40d88f311a6 0x1bdc06388ff1116 0xfc29186990a46) (w 0xfc34a8968807f 0x7b62b08548818f 0x60417b848b0985 0xfac1f2845e83df)))) (q (q (q (w 0xea42cd8bee8987 0xafc4c786c28a47 0x149e14e8bb717f6 0x16e614e8337186d) (w 0x1b96044808d0a25 0x1bde28d851d0a4d 0x22404680550a29 0x1dac39740558dca)) (q (w 0x2b41d882bf0796 0x23340f682eb0076 0x16fc2e481ef12aa 0xfc188866d1102) (w 0x7b64988043053a 0xb9446681ef121d 0x1bdc4de46e585d6 0x200c3d3872b0a46))) (q (q (w 0x21dc41e83a703da 0x1b9449881a5115a 0x72a0f6c03f0086 0xe9c53e41cb834a) (w 0x1c6e2e8866e8def 0x20c30b479386ca 0x130c25347e7810a 0x27cc4c186668987)) (q (w 0x129c28883e502fe 0x1bca261c4b30986 0x148c0f987f1933e 0x2fec15f8993014e) (w 0x20b60d2829d176e 0x1c545f7860b03e9 0x25d4416872d133e 0x17444aa854b0372))))) (q (q (q (q (w 0x20f42df84270b92 0x182e0d288ad10ee 0x604245843f0a25 0x25d402688cd0502) (w 0xa7415f882d015a 0x6944568877107a 0x4042b68322809b 0x25d45d48719066e)) (q (w 0x1e4c337851d0b3a 0x27643ed852317de 0x1cb4393899f0e82 0x118c30584cf009a) (w 0x131c261893f09a2 0x21dc457883f107a 0x24c41d3829d115a 0x26cc189866e809b))) (q (q (w 0x2ad43d187bb13b2 0x25742e18519137a 0x1b942b081a5009a 0xa7401f81ed1262) (w 0x31c4b189690086 0x31e51d8aa6809b 0x7b626f84db17f1 0x2592026c04d11c9)) (q (w 0x17244a842818c86 0x11ca191c66d154e 0x69457444c393ce 0xd84126899689a3) (w 0x94c1bf837902fe 0x255c16c81df0adb 0x16fc2e4895f05f2 0x21543368aa71222)))) (q (q (q (w 0x22cc421869b0622 0xb945e788ce8c17 0x11b415f82e305d6 0x11b60d287570a66) (w 0xb9446781ef1221 0x1474293804305d6 0x1cac291846d0a36 0x182c40188010f4e)) (q (w 0x2104458887b053a 0xfc3218281034a 0x10b422f41ef809a 0x8da236c50f0a2a) (w 0x1e9c2684237815a 0x102c215845e8a4f 0x1a6c0c0850f0a26 0x24cc01d8b928c17))) (q (q (w 0x2b415f872d0ed2 0xec430588cf05d6 0x190c24481a50902 0x117a372c4c7053a) (w 0x1b940f7482d8852 0x1bfa0f7c04d007e 0x190c47346e593de 0x1fea026c04d03de)) (q (w 0x1c1424b41ef8e06 0x1fec50148438fde 0x1c3441248638e62 0x13419c89630426) (w 0x220624588cc8e1b 0x263e18e85690cdd 0x21464b1831110a1 0xbac1728c191199)))))) (q (q (q (q (q (w 0x2202428c4c710a2 0x2b743fa872b0ae2 0x1c344288339053a 0xa622b8c04d007e) (w 0xdfc1bd827304a2 0x30ac17588cb0302 0x243417c869b05b2 0x2146523870d86c6)) (q (w 0x6942cc814f0a61 0x1e9c1b2836712ea 0xce43fa872b003e 0x276433685cf053a) (w 0x212a1b2c1eb0fde 0xd8c1b2885717be 0xd96428882505d6 0x21404185990c31))) (q (q (w 0x7ac3fb8aeb06ca 0xce4428821310a2 0x273c37788128427 0x6e00e801b059a) (w 0xb363a28803131d 0x1a4354871d1811 0x29c0a982690da6 0xc7c3378a170336)) (q (w 0x271415e8bb7063a 0x1fbc395874113b2 0xce414e8add0fea 0x232c30584808337) (w 0x21cc263819b05d6 0x66a134c8a91072 0x9a424788cb05d6 0x21cc41c88a90e1a)))) (q (q (q (w 0x1dec227419b8426 0x2fbc4c9874b074e 0x1f9c29184450c1e 0x7c0d285990b72) (w 0x1e9c3958aeb13b2 0x7ac3fa87f70fde 0x66c19c829d09ea 0x25d2134c2130cd6)) (q (w 0xe9c0a9885f029e 0x14c418f8793142e 0x1cac3a089d90a6e 0x19743fa87ef0f4e) (w 0xce414e81a50b32 0x7e431801e829f 0x20c2cc8b370c31 0xa7400f814f010a))) (q (q (w 0x84c0cd82690672 0x7e026803f0ae2 0x14bc28c856d11c1 0x77c2a288d9074e) (w 0x1e9c55b8a2b11be 0x6e42cc865d0fea 0x222432c865705b2 0x1a6c17c88e31032)) (q (w 0xd8c46a88e50912 0x86a0a7c3390622 0x1bd20cdc1890472 0x29c084846303e6) (w 0x1c740cd82c10b72 0x1b2403489750de2 0x1d0418e831f02a6 0x7ac3fa87ef0e56))))) (q (q (q (q (w 0x1e4c3378a170b86 0xce414e83870ce2 0x53c4278817110e 0xfc026801f11c6) (w 0x53e2318498809b 0x2252109c45b0a29 0x86e042807f079e 0x3e211cc5df0a95)) (q (w 0x3c01a42698302 0x147c4c84365801a 0x75c17e820a870f 0x113e0ac8974888b) (w 0x13722a2c16101b5 0x279c238456d8d16 0x18422b8c339057a 0x9ac1318a2b0f5e))) (q (q (w 0x29aa305c5c90b32 0x145c2cc860f078a 0x166458846ef8b92 0xeda377c6ef0e1b) (w 0x1d845358423070a 0x145c2cc87e70d5e 0xc4337860b02b2 0x2b5c33684230dde)) (q (w 0x1aec2cc8b110b92 0x147414f875682b3 0x29619f80a4870b 0x182e51581b905b1) (w 0x1abe28e829f0de9 0x12bc0a1840500b9 0x2c3ef46bb8952 0x14ba377c89f001a)))) (q (q (q (w 0x1fc426847618fe2 0x1e943e8477b8a32 0xcac12683308f5f 0x1f7e3ab8734849b) (w 0x1fc63fa87a70a5d 0x29ca40bc9e508e5 0x290c1e6482588c6 0x218e0d38a9e90a3)) (q (w 0x8c0bc80cf01e1 0x1f6c3f740cf804a 0x263e2cc80169103 0x26461d483a1130d) (w 0x9a24dbc5f10cf1 0x204415e49cf891e 0x146c28e89869023 0x940118a0a93cb))) (q (q (w 0x1e34556878a93cf 0x1c00285530ab2 0x18ec26149e98012 0x6941d389bd057e) (w 0x69413682be8987 0x146c28e86a084db 0x148c4f289bc9407 0x694407880b0032)) (q (w 0x9fc21f8ae48a47 0x7ec1e7853d0b16 0x1c543b489a50a5e 0x2e2439a87390f4a) (w 0x6a20fdc5170386 0x83a38acbd50e0e 0x1ce60118027052e 0x11ba505c52d08ed)))))))) (q (q (q (q (q (q (q (w 0x28ce4f087570a52 0x160a521ca070cb6 0x74c16f4a47845a 0x29be2fe807c94a7) (w 0x20b60c0882d0a21 0x1d5253cc28d04f9 0xd9c5b2475589ce 0x170428f8a0094fb)) (q (w 0x2a7e1a383289403 0xa8c14d8775103a 0x20760048007000a 0x20a413f83c50c25) (w 0x1ec4185853b040e 0x1d5c3b088190fa6 0x8c0138a010dea 0x20fa1e2c58d0a3e))) (q (q (w 0x1f421d8a01961a 0x2ab61a683289557 0x1d52566c6870fb9 0x24003800508c6) (w 0xf1441f47559402 0x1c3c680171042 0x20742df8009000a 0x9ec2fc88370eaa)) (q (w 0x2aac2f782790bfa 0x2b42b843c59042 0x1d563438b1c8ae3 0x464257857f0661) (w 0xf143aa87dc903b 0xf160048007000a 0x1d36356874d0685 0x19e22b8c4630ae1)))) (q (q (q (w 0x2b3433c47558d0e 0x140038009078a 0x940118268878b 0x190c3f04025861a) (w 0x20de3498a4c84d3 0x132424c80fb0655 0xdac06182d09403 0x1bf619f86fc949b)) (q (w 0x196a555c093020d 0x55c3384acd8b46 0x1b3a0abc36b05a2 0x26f43d04ad78baa) (w 0x240038005034a 0x156439c4ae58a2e 0x2b9440c830b15d3 0x196a41dc1591076))) (q (q (w 0x11c2572c72b0fea 0x196c3fa8783181e 0xcfc57282bf033e 0x5c2cc88110682) (w 0x1418585570e72 0x202c00480070032 0x2b4173829b101e 0x1e2c26187a095cb)) (q (w 0x2b441d883315ca 0xa6c1e2884705ce 0x2441f86450f2a 0x20ee4108007000a) (w 0x146c05780a71859 0x26f42618bef0a3a 0x202c00c82e5034a 0x2b961d3829b101e))))) (q (q (q (q (w 0x25ca012c48f0049 0x16642978aed8c76 0x2b9440c8ae9002e 0x20541868829074e) (w 0x19143ca88211076 0x1c0028009107e 0x2ba451f80169077 0x2400380050616)) (q (w 0x107c1b48c4295cb 0x944178b670cb6 0x2bc056833f102a 0xb940d282bf0576) (w 0x1cc43fb8ae50f16 0x267c3d289d90f3e 0x20ec3d187ab0f5a 0xa6c407880b0032))) (q (q (w 0x1e541e288471042 0x14004883f0c8a 0x2b41364019800e 0x20fc00c8268804b) (w 0x660048007000a 0x6863388a170341 0xcc2136c3a10d51 0x8b42c443c5845a)) (q (w 0x202e13b8582883f 0x14ea2fdc5fb14dd 0x29c04c480f8846 0x208622686168133) (w 0x114a417c46308e1 0x119c3ab483b8836 0x78c1704a17854e 0xbdc0c0837694df)))) (q (q (q (w 0x2c4613d81e295cb 0x2c5e33e86210cf5 0x5360a5814d0ce1 0x2cde2fb84eb0cf9) (w 0x2d6e253843b0b01 0x11125b2cbb90031 0x8c01384458aae 0x1a8c1344b858032)) (q (w 0x156400b8829171b 0x1c5c2878d0f4a 0x20525c8c009000a 0x2c325d3c2eb01a6) (w 0x36403e8baf89de 0xb8c16c81d305b6 0x178c2c04bbd8032 0xb8c39c4bc787d6))) (q (q (w 0x5c0ac82688e73 0x2ccc5c8878d0e72 0xb8c0048007000a 0x1e2a134c019107e) (w 0x6416d8269174e 0xb8c41f86450f2a 0x9a600380050012 0x19ec33c843b00f9)) (q (w 0xb8c16c868703a6 0x17ec588407d8032 0x33c03e8679000e 0x6417182d90d0e) (w 0x1f40b2867a819f 0x33c3c882eb1032 0x9a4423868705b6 0x20fc32287950032)))))) (q (q (q (q (q (w 0x1c002800905c6 0xbac5de881880fb 0x2432287950f22 0xb6c0698007000a) (w 0x33e171883f0032 0x279a134c2e316c9 0x5a2fdc019091a 0x2e14574878d0c16)) (q (w 0x9a43c882eb1032 0x1f43d880cf108e 0x1441f86450f2a 0xb8c00c8009000e) (w 0x1f840ac884680fb 0x1c002868f0d0e 0x19fc33d40cf8012 0x182e1d983ca84d3))) (q (q (w 0xe6e1cd851b0a65 0x7d421f827f0c65 0x152c1d881b9078e 0x20cc3e585df17d6) (w 0x14cc4e9858b0a32 0x24003800517de 0x174c3374739834a 0x1e943e88ac89033)) (q (w 0x16640ac86a3108e 0x9fc06786430fc2 0x2ba4107878d002e 0x1c0028027170a) (w 0x2c3a011c0230012 0x69400b89730c76 0x19143ca80230f16 0x1c00486430fc2)))) (q (q (q (w 0x267c39c4027800a 0x11bc38887650f0a 0x1f431d863d1486 0x17ec40a40cf874e) (w 0x19143ca863f004a 0x1ce600380050012 0x1f439c80cf0d69 0x1e54011878b034a)) (q (w 0x2432187e10c8a 0x9c1d38005000e 0x26f2011c829107e 0x9e0d284c30c7a) (w 0x17ec3c880ad08ed 0x19143ca87ab13de 0xe9c00380050012 0x2ba43c68017171a))) (q (q (w 0x1c0028009170a 0x29c2ce8522819f 0x9c5f78017015e 0x24003800513d2) (w 0x1e2c39c8a63074e 0x19143ca83a7019e 0x1f400380050012 0x1a7a011c0231052)) (q (w 0x1f61bd83770c56 0x1c00280230fb9 0x9ec40540238012 0x56400b40cf83c6) (w 0xd0405482c28987 0x1417c87dc8153 0x8c00c8009000e 0x1e01d860a800b))))) (q (q (q (q (w 0x121a004c7a51379 0x13a424140198756 0xe9c4f680268047 0x17ee30e85108a47) (w 0xf2a305c5df0b01 0xf2e01d8bf71076 0x291a30ec67f0cf1 0x156432b462b8bea)) (q (w 0x202e05685228e73 0xafa40ac2f505bd 0x1f8a14fc19f053e 0xdc01a829b05c2) (w 0x305c29e4829800a 0x107422748338382 0x113e09a811c883b 0x265a41dc0051305))) (q (q (w 0x1402e483f800a 0x211e002899880bb 0x286a4c1c00513e5 0x145b74997800a) (w 0x279e0028b349333 0x1ffa4f4c0051655 0x1401c47ff800a 0x21d600288748073)) (q (w 0x1d201bc005006d 0x1401a4075800a 0x1c60028070806b 0x1ca43cc00510f1) (w 0x145c34073800a 0x21f6002887c93e7 0x8ea50dc00517f1 0x141b2423b800a)))) (q (q (q (w 0x7b600281ec86cb 0x1e42002c0050d75 0x2214006800f0016 0x25f435b82ce8d77) (w 0xa5c31c4a4786c6 0x3c3f14ac98d26 0x2ba6448800d0016 0x1a04588c5fd0cf1)) (q (w 0x110409589949657 0x11065dd84f709f6 0xcfc1b687510d85 0xa541bc436d8672) (w 0x5d402e47518d32 0x5d634c875106f6 0x152a3a8c5a31509 0x2cd62aa8b3383aa))) (q (q (w 0x2f2a5b2c131023d 0x50c02e4b6f88d2 0x4d45c04b858826 0x1c0638088069703) (w 0x279a131c2630e35 0xd4402e471b8af2 0x8bc2c34b87869e 0x2e462c68572971b)) (q (w 0x18c25d3c35f1075 0x7fc1bb4bbd852e 0xcac0ca81310362 0xbc416382d90652) (w 0x4cc4bf4bcb80ae 0x18f415f4bcb9796 0x1564106463d8a66 0x6e40e188890616))))))) (q (q (q (q (q (q (w 0x1525e7c08b010e 0x164c56d40558912 0x2b6e046808b0b16 0xe9c30787af0a5d) (w 0x281c57047af889a 0x12b25e9cb290fa2 0x2adc29d4bd78236 0x2f8e2cc8a6a97bb)) (q (w 0xcba5fcc5930a61 0x80c16d4c058236 0x5b427d4c0985c2 0x152410185609817) (w 0x2b454d42038aa2 0x15602a88ae9537 0x19ba606c3ed094d 0xda43374c0f8bb6))) (q (q (w 0x1eca60cc5d1182f 0x1ece046808b0bce 0x3e407b809b0175 0x146044808700a2) (w 0x15204dc3a308dd 0xe4c1d5405595e2 0x8340c881b495e3 0x6441064c1b841e)) (q (w 0x308e0458087041e 0x1724455868d15ed 0x2bde2ce86c28d1b 0x2bca614c1910361) (w 0x2bce2cc88ab0aa6 0x162c616ca6d112d 0x22ac45986990c6a 0x22c2df85c90d1a)))) (q (q (q (w 0x19ba046c517011a 0x2241bf468d95aa 0x270459d4c2f8116 0xa6c0d28bcf1586) (w 0x313c4488889110a 0xc1417c830b061a 0x22ac34c8c2f05c6 0x1b4035806f02b2)) (q (w 0x190c459408d811a 0x11ba046c08d1383 0x225c1d38b6196c2 0x196c3fa87a70f06) (w 0x228c32188b315e6 0x1c3c169408d811a 0x23604688ae8e1f 0x9ae337826b1675))) (q (q (w 0x22345e7c645115d 0x1e9c53b488d85ce 0x14642c6860f0fa6 0x22ac4538a77889a) (w 0x227c2df85e70be2 0x23445b889700aa 0xec56588ae985f 0xec42a58767079a)) (q (w 0x11340dc8c2f0aa2 0x2b2e02a889f112e 0x113430c81e9180d 0x222402a889f112e) (w 0x30c60dc854b0aae 0x1e946188af31381 0x222401d83cd0eca 0x15441d8854b0aae))))) (q (q (q (q (w 0x225c22681b9185e 0x2b2c3e98055113e 0x1c7c14240559156 0x22ba1e6c1c90e12) (w 0x154c457405580aa 0x6e4617854b00aa 0x22bc34187b280ab 0x39a384c08d116e)) (q (w 0x19140da40c38186 0x155c1858c23041e 0x14e045808700a6 0x313c0d28a2909a1) (w 0x26dc1bf88a7060a 0x224036806b00de 0x23445b86870116 0x222401d80531112))) (q (q (w 0x2b7c448888d00a6 0x22ac02a808d116e 0x2f8a029c8af0e12 0xa6c1694055874e) (w 0x14e029889680d7 0x228c2cc85171859 0x1b655e88b300a6 0x22bc3418adb14e9)) (q (w 0x145c04688b71166 0x1b445580531146 0x1a1c4574053957a 0x22aa036c08d116e) (w 0x23445b859915b6 0x1bc534805280df 0x14e0368abd1166 0xb62036c0110175)))) (q (q (q (w 0x1e945b0406f839e 0x8bc2c1408793c2 0x22e0c981b08113 0x14c442848d115d) (w 0x22141868050811b 0x22bc0468bcf00a6 0x14e28b8a6c80a3 0x28f2046c3390cb9)) (q (w 0xb9c15e40e78996 0xce44084193815a 0x73e26484f68363 0x1e22384c3631711) (w 0x3450d47b38dd2 0x3c00687fe9023 0x240a442c0510016 0x3c3c6488992e6))) (q (q (w 0x2236028800d0016 0x2bc22a2c09f0a89 0x9dc60948918862 0x227e17a8a52912f) (w 0x2cd220ec0850839 0x147c54a48a38bd6 0x22ae28c8b90914f 0x2b9a457c8311789)) (q (w 0xa742b848b38102 0x136156804c8ae3 0xdb200fc669003d 0x164260436d8682) (w 0x1ec30044bf897e 0x165c43144c18bfe 0x18062b188608bff 0x92026c6690099)))))) (q (q (q (w 0x79c00f402585d6 0x21861518a46803f 0x120a408c0511021 0x9ec408486381b2) (w 0x137634284dc916f 0x34007800b0fc1 0x1bdc499468580a2 0x27060c085128fc3)) (q (w 0x118c379899f0fc1 0xcc406b8b808fc3 0x244449182e10652 0x25043f0829b053a) (w 0x9e413d867b09ce 0x19e433d843b0c06 0x145c32288fd12be 0x1f86321895712ca))) (q (q (w 0x1a1250dc5f90cf1 0x190c33d8baf09e2 0x13bc2fb86769453 0x294e50d8a28948f) (w 0x1f82536c165116d 0x17bc51447e194a6 0x279a3f0c7e10cf2 0xb624f3c051045a)) (q (w 0x103c2624a2983a6 0xeb425784a7026e 0x11940cf8988875b 0x1f8634387e09313) (w 0xd96028800b06c9 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,8191340760960827867280),(3,99135717566478937183559705),(4,229254751658020),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,1035949973911912598),(13,684577933243072517),(15,8855247873136459685929),(17,120411020058774),(18,328791913211961369),(19,13134410574043881480212),(20,1614018),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,145138219417609),(31,1144037462735388731),(32,10201727113),(33,1376393),(38,1080956278068961333),(39,15089778950057228369924),(40,145),(41,68726725337161),(42,68727060840521),(46,112161730035856),(52,14942214005766452543494),(53,11437233557519181594646),(54,98966986522773),(55,101167352062115),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,628949711434243423717796806816),(67,27985281092),(68,1071986469458370723),(69,94569476980901),(70,1711436585125765173),(72,1252017190694215701),(75,1270064574820999191),(76,130869245478029966314749971),(77,186922480279625),(82,208915598319661),(84,93091900048575592447320089),(88,10182836931263069331474),(92,85772108734610),(93,98966516703378),(94,98966516727957),(97,84626873656075871471214600),(98,1252017190694215698),(99,1607854893543809118),(103,8707921675158453280930),(109,819742003801809042),(111,208915598368813),(112,4259959620605676836568078430114822400486981636),(113,22817759300),(115,1720444883556900943),(151,11437553315291949621270),(166,210015244001311),(167,190221820583962),(171,115463853326510728799469599),(172,69827377897575),(184,1297054836638056472),(185,1297089471455674396),(186,75264524520491884555264144),(193,1008894837821505688),(197,1603350193733214249),(198,13577312605487772573765),(199,93997598262078939068661795),(201,11363464595622852968473),(205,1342130966160039973),(208,7748194934382456952470509958856710),(209,180327491051527),(212,10773132750418941878306),(216,37782916625420250870333460),(217,98967322140834),(218,98967590576290),(219,98967590600869),(228,10847144907794660253730),(229,1333096279584350225),(231,1585336894333083728),(240,819750800968704162),(241,1035923583082487970),(242,1035927981128999074),(245,1711436585461309493),(246,8302039231554921971856),(247,3121467),(248,11363460092572981239833),(249,1769969080590188548),(252,1333096279584350215),(253,348489188809682956153051139841527734673416),(257,9150666055327893995705),(265,77380144799410672119685280),(269,22012264465),(283,1531268958182088729),(284,1085496718383702182),(285,69822808711140571769716880),(294,12550774938),(297,8855509141296394911912),(305,1720444884227596335),(308,140204713058526),(309,14094924830807067254831),(310,14647025561592578228228),(320,136905304801392),(322,1369121227842879528),(323,1369155862660497452),(324,1369155862660481064),(332,1080961229026328744),(335,1387139475112747028),(358,1039908020416364322709259640882),(394,101167352111267),(395,120960977551519),(396,12101392913613734617113),(401,14094366441079263076446),(410,12765570287405265018909),(418,14315231881091403317276),(434,113261375897751),(438,20770729053268071102268319071845089284),(450,229253677752355),(451,1612350796187099174),(453,2292152470062705267505270049783812),(454,126034132625999394608021571),(461,195717969240100),(462,22817644611),(469,126457663250626),(470,1135030266299637957),(471,1671365),(475,1468216364308684866),(476,1468229558850871362),(481,131956429430990),(482,129205167055002),(485,6815701749346197538292087801585689),(486,30829416388282042290593826),(509,1053954476615459010),(511,1612349146650714147),(524,4612122919273658540085),(526,14462675240287337824262),(527,1071985917487964335),(535,9445818463007429746864),(544,479133691420857509088199139048465979457540),(546,9187518980837935972488),(549,190221820584010),(551,851282594758877330),(552,67405731997307390244651154),(553,12396716473473078771788),(558,123159329751244),(559,131955422773452),(560,130307161989326),(566,77380107905922524700573856),(607,138553499295962),(608,1144046262788374758),(609,72542707243241762295095399),(616,1603343596931948585),(617,4685936919366223913033),(622,17114800353),(639,193520556818449),(645,633898146602654643770208157857),(657,3025594821651047194644),(658,231454378844210),(659,1896077572711030825),(674,100065961246871),(693,1715924790650994720),(694,2089185),(696,4612095878432830169113),(731,138554573168874),(732,1387141124380196893),(765,633898146713357626210938224800),(767,195720250826797),(768,1603407919570575428),(773,1085497268340842698),(774,14056689230934203318292),(782,140204713058542),(789,1062978720179380399),(798,107605761446326966176481300),(800,237501088940082),(834,1135020367473262716),(838,572025879535271996),(848,14351864145614343290884),(849,1603350194404778057),(850,14499438098204019703812),(851,14757800599428658323474),(852,14647012050793696116740),(853,14794586003383372529668),(854,14794631044877875544068),(855,231452701007907),(856,27985420396),(857,197370860912734),(858,53881573244964),(859,127006881472551),(860,3547433),(861,927837191354384408),(864,3318025),(865,14315015698961427202052),(866,188181697009966716149051817988),(867,14610163604140780027908),(868,14794640053176776130566),(869,14942204997467551956996),(870,15495535255487798001684),(871,14351918195407746891782),(872,9187559534671232942104),(873,14610172612439680614406),(874,124825206662251983023669283),(875,130869835760325128897200163),(876,9445818436615727816864),(877,127243058301481241373081635),(878,3252501),(880,17046683717),(882,187473309876274),(883,3514649),(884,3547417),(885,3186971),(886,3219739),(887,8265069193209423577184),(889,233103042428978),(890,231453774987314),(891,195720653922377),(894,1711436585461260333),(895,235302065684530),(896,3137883),(897,3547451),(898,3383643),(900,11437553315291949621286),(902,24764194929),(903,138665908974841367788668502024),(905,3449129),(906,205513764180521758627308027908),(907,120409073991827),(908,3219755),(909,8744815148463740502160),(916,3416373),(917,3449141),(920,3547445),(921,22817759237),(923,3449143),(924,9445854494552153850025),(925,3547447),(928,3383611),(929,3416379),(932,3416411),(933,210015244394575),(934,188185324230183448801647394820),(936,1603350193397932105),(937,193137688850243785514731831302),(938,17114800366),(939,229254751731762),(940,3219787),(941,3187015),(943,3252551),(944,486442641329258546),(947,3449161),(948,3481929),(949,3514697),(951,3187019),(952,8519572712786697987837128723267588),(954,873800593164091450),(957,4169446090902021226537),(960,2892117),(961,3449173),(963,187473309950002),(965,873790697559441448),(966,1035934577795940454),(968,873787398353469464),(969,1720444884227678255),(970,873797294629208116),(974,3023201),(975,3514721),(976,106663500726344),(978,3416421),(979,3449189),(980,132506722296015),(983,4169459615997574783049),(985,2793753),(986,208915598368797),(989,3383659),(990,3416427),(992,3481963),(995,2515296122368746694291070814126084),(996,3187055),(997,1053948976305422442),(998,208915598811213),(999,8302034752695648379030),(1002,9445818464106941358256),(1003,1144020968852832382),(1005,227055728476210),(1006,136352462291090),(1007,170980635459634),(1008,140204444532860),(1009,873798394140835894),(1010,12080996517),(1011,202317723713553),(1012,130857655943341),(1013,1058466322244468931),(1014,11363757331797856657449),(1016,209464213651524),(1017,9298240007917838893258),(1022,38387564232380472663433271),(1023,1071983717927633042),(1029,3025594821651047194649),(1030,923340188796805266),(1031,13208364209366475989071),(1032,113261375971486),(1034,100616656699542),(1035,24785488329540690105483284),(1036,1720444883825385534),(1038,8818602135206086795423),(1040,13577312605487772540976),(1042,186923084062745),(1044,873787397950054451),(1045,1071986469458288813),(1046,633897843965326331745379377305),(1047,22817759252),(1049,886454532439454422123831173156),(1051,1139543209493856425),(1053,1139541013624488080),(1055,8781708628913437245584),(1057,1715923141182242890),(1059,1139532216457855120),(1060,17613853160288775911932482322849480708),(1062,12349530259),(1064,1616836251590639624),(1066,1720444882952609847),(1068,131957099831405),(1070,195720318378052),(1072,945879890288338208386951086135),(1073,122060287697055),(1074,1004404981955256466),(1076,109411956125732189210689610),(1078,1144042956669296749),(1080,1612358492768493606),(1082,118760276246674),(1084,8892402629445491589264),(1086,72846562340409221231902864),(1088,209463542431794),(1090,1071983718733037726),(1092,819723859242139702),(1094,1035941175671111782),(1096,15436701895),(1099,102266125508775),(1101,981897980142665818),(1103,100617059377302),(1105,132506654728361),(1107,1612358492768493638),(1109,1630365194897940554),(1111,569483248557709473859642834972),(1113,23575750731575332442406918),(1115,131405465313438),(1207,118760544854169),(1208,3121509),(1209,68727060709449),(1210,14462598659850004201478),(1211,1582191371073917402547305542893572),(1212,2089281327771555914135819929124868),(1213,986402131136774339),(1214,1720444884026351671),(1215,12550840474),(1216,1148547112361484495),(1217,139101912670352),(1218,3383607),(1219,1541626551262151142884897198227460),(1220,13792282050633323421748935245095288836),(1221,1541626553982603198922534064013316),(1222,1062978719374139562),(1223,8855310942778535420013),(1224,170849024859902946555495235588),(1225,14499483139698522718212),(1226,1582216129875072045039775274549252),(1227,1139543212781961360),(1228,1085497818096042128),(1229,441402795825184788),(1230,1603343596932317252),(1231,3481957),(1232,486442641933279282),(1233,999920078253678739),(1234,3481959),(1235,846779546028318874),(1236,1067474072664383642),(1237,1148554810352296158),(1238,1630371791967707210),(1239,1085496718316355754),(1240,1121523314097201315),(1241,1630365194897940522),(1242,1071985917487964323),(1243,140754603040999),(1244,59380205314121),(1245,195720318345252),(1246,195719647010852),(1247,3383655),(1248,9445746397715736690841),(1249,255045269358160792482652389396),(1250,11363757331797856657444),(1251,1040432681274646678),(1252,4685954936513512489010),(1253,1724918794155491336),(1254,98959737905157),(1255,9187491959788853690504),(1256,11400367093718708535338),(1257,195719982514212),(1258,140202431004822),(1259,228704928907296),(1260,3383679),(1261,2924853),(1262,3137865),(1263,38387564200849227488149509),(1264,3416405),(1265,22079488068),(1266,245135098992517561557031370756),(1267,130857655820463),(1268,1139534415615328400),(1269,187473981096004),(1270,196268329041940),(1271,3514709),(1272,235850747641876),(1273,1071985916481134736),(1274,9187564043772244574344),(1275,1058467972921188506),(1276,101167351906343),(1277,120409812099222),(1278,12282405014),(1279,14496292887),(1280,104579020214680094220443730),(1281,1751954682080706564),(1282,3137845),(1283,3416445),(1284,140754603090151),(1285,186924291891220),(1286,16711606422),(1287,129207314800794),(1288,1153054008107409568),(1289,169883070087230),(1290,16980074650),(1291,229254751510547),(1292,38387453335714659312222246),(1293,140754603040943),(1294,1607829052335882248),(1295,123709756735638),(1296,187475256262750),(1297,194072326029406),(1298,1153061707843354831),(1299,140754603008207),(1300,101167352111273),(1301,1612358493171146790),(1302,196819964190790),(1303,1612358493171146822),(1304,3121493),(1305,229255489929266),(1306,23891599365),(1307,4685968444561870536740),(1308,4611956265194912890916),(1309,3137893),(1310,1720444883556876367),(1311,25502392433),(1312,12349530135),(1313,229256563671090),(1314,495455339551440964),(1315,140754603040975),(1316,25703719020),(1317,1860056472475123774),(1318,93696436745360302324047897),(1319,195735887355940),(1320,1153024870512320663),(1322,84627500836372126210662420),(1323,77380144830941916288123055),(1324,12282306726),(1325,1085495069048692899),(1326,70126220762173494508462216),(1327,4686036005152813965367),(1328,2271904730338006148787891343589382),(1329,23958536260),(1330,59380540784713),(1331,1071983718196175011),(1332,23958888556),(1333,68726725296196),(1334,1076482920313839767),(1335,8486326528306989777046),(1336,25502392427),(1337,186922480082969),(1339,508967238213836873),(1340,1071952929991499942),(1341,7343049350197241128486661276581930),(1342,1720444883153936415),(1343,196271215042620),(1344,23891632205),(1345,205521017735412419855581757444),(1346,1603340847549096009),(1347,1612420065151172646),(1348,131403384914083),(1349,13577312604388260913200),(1350,13577312605488510935113),(1351,196271215050812),(1352,187475122028604),(1353,209464213651492),(1355,486442641329111076),(1356,210563725279268),(1357,3984938117769621577753),(1358,70730351788226115544768659),(1359,12550840490),(1360,1071983718196240547),(1361,9335137999664952508592),(1362,1121496923871953046),(1363,1720444884228071518),(1364,22817759305),(1365,10404224882845128286229),(1366,16980074666),(1367,25502916733),(1368,1860040527677153333),(1369,1612349146650828835),(1370,29621376075439943899824169),(1371,3449191),(1372,3137895),(1373,33249260510079333622521897),(1375,1585329197751713865),(1376,13208364209366475661353),(1377,11363446580124630417433),(1378,130857655943277),(1379,16644915299),(1380,9335137998565172445353),(1382,25502392397),(1383,563003286043983904),(1384,209465488818270),(1385,572025879535648862),(1386,25703718972),(1387,963155738054457713162245505030),(1388,3121511),(1390,208915598368821),(1392,208915598811243),(1393,17114833118),(1394,1013413282533736601),(1396,927841590474686518),(1397,3481969),(1398,68727060848713),(1399,1071984270166532259),(1402,4685981958111276711986),(1403,117269973957713831009583108),(1404,14899937351),(1405,1477242806694649926),(1406,846773498311606425),(1407,22817611796),(1408,8523395668385687912600),(1409,1657393389933281360),(1410,140203907670238),(1411,1891580569482674205),(1412,572025879736991806),(1413,140204444598494),(1414,17114800350),(1415,68727060840484),(1416,140754603008175),(1417,563012083211141200),(1418,1148554809949610206),(1419,140203907686622),(1420,15705358435),(1421,1117005968963780752),(1422,17181958303),(1423,102266795630643),(1424,53881573285924),(1425,441397848358428713),(1426,140754603090095),(1427,12282224793),(1428,111225787599529900138831945),(1429,140204712976559),(1430,127005875265686),(1431,11585127268431583174682),(1432,15503646889),(1433,1071984270166581417),(1435,140203504918735),(1436,4612194985665668546608),(1437,196819964190758),(1438,1769960285570908164),(1439,123156108107928),(1440,17114710235),(1441,210021687222382),(1442,129205234262179),(1443,1720444883825385566),(1444,140203505017054),(1445,210564866211900),(1446,103366643736739),(1447,486447589735604274),(1448,12080865429),(1449,129205234262191),(1450,1044962120431952041),(1451,1153045212282880157),(1452,4612194985665668710460),(1453,8707921669664318021834),(1454,1711436585461702716),(1455,138555109646523),(1456,195735887642692),(1457,13577366650332568428592),(1458,981873240057274514),(1459,1720444883153903647),(1460,123159329751243),(1461,208915598319645),(1462,129205234262189),(1463,14647124667723489001476),(1464,77380144799411771899748512),(1465,122608164495519),(1466,1153024871049175195),(1467,1062978720179642575),(1468,9445579743636118282393),(1469,130857387548838),(1470,1058467972988494031),(1471,1008928922883293336),(1473,1053942376752324662),(1474,1067474620406661264),(1475,918838240383246480),(1476,11437260581316170539046),(1477,14499618266382263214146),(1478,1062978718233223331),(1479,2842965),(1481,180324806475784),(1482,195718640074773),(1483,11363446580124630458393),(1484,4058747612061388652585),(1485,22817685581),(1486,6715425547391542304807),(1487,188180185373013794954013704196),(1488,38387010757986372278476850),(1489,3456766604104390090580079209756419800803966982),(1490,1878054926186668085),(1491,1139541013624758416),(1492,21103076649220553042591711637287256068),(1493,123159329734855),(1494,228706942304350),(1495,17114800335),(1496,1477295581642145860),(1497,4685981958111478136905),(1498,13208440772759499759657),(1499,11363460092572981370921),(1500,12349530265),(1501,1585320401457225801),(1502,9445818464107210014889),(1503,122060287697049),(1504,76775054691296551500177561),(1505,9445818464107209818285),(1507,1085497268340744399),(1508,32519827679035182930103067644340899849279394332676),(1509,846779546565255325),(1510,756688303839051797),(1512,106394327247843223942012952),(1513,4612194984016065863753),(1514,1751945887061426180),(1515,990912328102273171),(1516,12282175638),(1517,1499289),(1518,1896075923175522374),(1519,16711606425),(1520,16980328538),(1521,68727060840516),(1522,14093884491596093153335),(1523,107605761513880960587153444),(1524,186929056989236),(1525,1085496718383702214),(1526,1720568580225638479),(1527,1603340845535633449),(1528,52177918696914125417981485187881730066),(1529,1657386792662081613),(1530,130857387450534),(1531,12101424440460393652249),(1532,1603350194002083876),(1533,1387141124581662749),(1534,1071986469458256035),(1535,4103490942438558604681512558470662736918396932),(1536,93694038668630720082337819),(1537,186921876103193),(1538,986391685037899923),(1539,195720318099492),(1540,128105386942614),(1541,1585320401456848921),(1542,1058467972988494019),(1543,1720444883556614191),(1544,125736254805352517990801458),(1546,633898146676459639962121011406),(1547,1720444884026318895),(1548,1720444884227645487),(1549,70124486750212318741995656),(1550,118789505801816912536059908),(1551,8855491096657959706676),(1552,117570471193480834744107012),(1554,22817447955),(1555,229256563482677),(1556,94569275646117),(1557,562982392772861993),(1562,1117019159948812395),(1570,74961001748459372992938128),(1571,510089935508051612032952303656),(1573,38388006895682099480059957),(1575,927840490963058740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466541,get4 s2466541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294e4a98afb1255 0x247a53ac09f0239 0x15c2624a958b32 0x129c09b811c957b) (w 0x69446b4acb895e 0x2b7e440865a95b7 0xfc2573c4e71619 0xa8c4754af1880a)) (q (w 0x194c1bc4af391da 0x9bc2108a60966b 0x1c14338866d092e 0x2cd43184a6193b2) (w 0xccc47c858304e2 0x197c2c5859911ee 0x190c47e865b14e2 0x4ec41f4b358c8a))) (q (q (w 0x9dc139837906fe 0x215447582f905b2 0x14432289e711da 0x1c6e028871a9703) (w 0x160c54482550651 0x1743ca822b0e36 0xfac1f283ed189e 0x14408d81130232)) (q (w 0x64453c81b69513 0x2e465688a7094f3 0x2f163ab88010ce9 0x191426f84db189d) (w 0x29161d38a44979f 0x282609c4890901 0x29aa611c0d5022e 0x30be2c98c2d8a32)))) (q (q (q (w 0x23bc1d3864311fa 0x1a0c33c4c318c8a 0x1e0c3228be89867 0x190c47e865b0fea) (w 0x74c52c4c378c8a 0x215401f88eb1873 0x13a462789e711da 0x30dc23188f109ca)) (q (w 0x276461888f709ea 0x23fc263865b0fde 0x191432188fd0eaa 0x2f3c34d8b80986f) (w 0x1fbc4ec8c3711e6 0x131c61888f70cb6 0x190c47e875511fe 0x266431a4c378c8a))) (q (q (w 0x30ee028850502fe 0x2e044008a071669 0x131c61888f70d2e 0x166447c875511fe) (w 0x191432188fd186e 0x18c43278208966b 0x23b459a803f0ab2 0x1d5413b8271045a)) (q (w 0x190c47e859911f2 0x30dc2c585830fca 0x2cd63228c3111ee 0x23f42cc869911f1) (w 0x2e063228c370c86 0x1741f2844b11e1 0x197c3f787050696 0x131c19582270666))))) (q (q (q (q (w 0xf442c1864311fa 0x10cc59a8c4f02c6 0x23dc61b858b0b02 0x112e02886451862) (w 0x23b401f85591779 0x23e42c587550896 0x190c47e8c370b32 0x2e0459a8bcf0c8a)) (q (w 0x23fc0ac88f88897 0x17d42fc85e511ea 0x2e0601f88ec966b 0xccc1be832b052e) (w 0x19b44008a070cbe 0x131c2f0869911fe 0x58c0af8bcf0b7e 0x30c447b8b35189e))) (q (q (w 0x112c21d864311fa 0x13c447f415f8c8a 0x57c47c859915a6 0x16fc21d8b35189e) (w 0x190c47e84c70896 0x57e3228c3111ee 0x2f8a064c0c900e1 0xa8c16a444b95da)) (q (w 0x112c47e4bcf86c6 0x23bc32283a70c86 0x29ac47e4c378c8a 0x23bc1d385170c86) (w 0x144a535c64511ea 0x1edc0ae876b1762 0x2cd42f1853b189e 0xec444885810b7e)))) (q (q (q (w 0x1a5c24484830902 0x23e428b864311fa 0x30c447b815f186e 0x191447a88ef074e) (w 0x11bc23188f082bb 0x1ec40b089e1095e 0x2cd42f1853b189e 0xec444885810b7e)) (q (w 0x23e428b84830902 0x30c447b815f186e 0x190c47e88f5074e 0x23b25d8c64511de) (w 0x2ac5d488f1103a 0x11dc5f6866f08c6 0x27843cf880508de 0x214c3d887b7134a))) (q (q (w 0x26ac47f888b1036 0x178c62785bf02be 0x23dc59a8c3711f2 0x191432188fd1862) (w 0x3645ce88d28157 0xec40dc84870416 0x313c055853b1676 0x16fc59a85e30fca)) (q (w 0x190c47e85810b0e 0x57c61b88f90a2e 0x20763228c3111ee 0x285c5cec80112f9) (w 0x23ac198897911da 0x3640b083b50766 0x313c29d8b3b028a 0x2cd42f180ab0afe)))))) (q (q (q (q (q (w 0x23f4445881b0b7e 0x26ac47f85170c86 0x23dc0af8c3711f2 0x2ae32283a71862) (w 0x18bc40dc42916d1 0x207444884870156 0x195424688bb0082 0x23cc5d886510c9a)) (q (w 0x162c2d185a502ba 0x23f447783a714d6 0x30dc47c815f0c86 0x2ae028864511ea) (w 0x1cdc32b82e31711 0xd8c40186970912 0x23b44758855007e 0x313c45189e703be))) (q (q (w 0x6e40af89ab11fe 0x30c447b85df0a96 0x30dc47c85530f52 0x272a0aec0ab0c8a) (w 0x23b446988550076 0x23ac43a89f303a2 0x34406c80d51176 0x57c4d588ff0906)) (q (w 0x2fac1df83b10a96 0x177c47783a70aa6 0x23e461888f70156 0x1440ae8645186e) (w 0x4340028174903b 0x1e0c237846311e2 0x26642d5865b0fea 0x23bc1d3858b0b5a)))) (q (q (q (w 0x57c40e865502ba 0x30dc47c8c3111ee 0x144322864311fa 0x2074244864d182a) (w 0x30c447b85df0f52 0x30dc47c80ab0aa6 0x14195415d8c8a 0x92444b83ef1512)) (q (w 0x160c31883930802 0x177c2a5815f0b02 0x30c447b8beb0856 0x30dc47c80ab0aa6) (w 0x11820bac0510c8a 0x154c5f5842b096a 0x30c447b89990156 0x1443228c3711f2))) (q (q (w 0x313c52d8794903b 0x2074254810d0222 0x10ac0af839307de 0x2664055855317d6) (w 0x23dc61b88f90b56 0x207602886451862 0x12bc478846317d1 0x1fd4627810b0f06)) (q (w 0x26bc32d8277112e 0x162c2d68999103a 0x190c47e842b02ea 0x177c2a58beb02be) (w 0x2ac2a98c3111ee 0x1443228c3711f2 0x12240bb851282eb 0xfa0bbc4c911e6))))) (q (q (q (q (w 0x23b4611807103a2 0x15f425a8141065e 0x12bc25480050726 0x23fc0bb88f1021a) (w 0x152c5f5815f1356 0x18bc4cc85ad02ba 0x2ac2ef855302ea 0x30dc47c8c3111ee)) (q (w 0x313a0aec0510c8a 0x18dc139815d0f52 0x23dc2ef854b02ea 0x23e405585531862) (w 0x2d820aec645186e 0x196c3fa87a70f06 0xe9c32188fd02eb 0x1c20bbc64511de))) (q (q (w 0x65462780d581aa 0x5dc2c5858304ee 0x19343d483bf0906 0x152c5f5815f02ba) (w 0x154c61888f70bbe 0x191461b88f90156 0x27a44c186668157 0x18c4317829508b6)) (q (w 0xa541c0415d80a2 0x5de281837c82bf 0x17b433b45038cf6 0x193605588fa8bdb) (w 0x127424b81531555 0x19de34e8bbc893b 0x19f240ec16114e9 0x155c2a545fd8bfa)))) (q (q (q (w 0x26ae08684a891a7 0x272e00a83e90465 0xfbe218839307dd 0x1ce618586990e71) (w 0x34005800f0ee9 0x9e41184a6b80a2 0x2cea53ac5870b02 0x1b3c1a24a899572)) (q (w 0x10940aa823f025a 0x20cc0fa82bb057e 0x2cec29f82cf05a6 0x26fc4c286b90e62) (w 0x69429987a30f5a 0x4b617281c30a2e 0x129c0aac1371039 0x8fe21a84af13aa))) (q (q (w 0xb3e028800f188d 0x160a169c61b0bf5 0x2e1a1a2c0511076 0x102c22f442580a2) (w 0xb82289c50f0a26 0x14a2fdc679116e 0x13b458d461b8b26 0x3112419c05109d6)) (q (w 0x2ee2555c051001e 0x9540da4b1b85f6 0x2d8628c8bf8966b 0x3c00680390a9d) (w 0x153e02888110016 0xcac113811300b9 0x25e25b4c0510652 0x1d325c3c46508ce))))))) (q (q (q (q (q (q (w 0x14441d474d848e 0x20fe028883e9077 0x10202ec05100b9 0x144423404180a2) (w 0x260e0288982908f 0x26624cbc051132d 0x1444f4499980a2 0x3e028800e93d3)) (q (w 0x32005c0510015 0x14443c400d80a2 0x27ce02889f290f3 0x8ea43ec05110f9) (w 0x1440f6423b80a2 0x16028800483db 0x2e9a5c2c0511709 0x1794005405180a2))) (q (q (w 0xd4c02e4ba78bc6 0xd2402e435586aa 0x8ac0064bb18696 0x174c35988708457) (w 0xcf419d89868d67 0xc9419082a90556 0xc864ed87ec8553 0x17219dc35316d9)) (q (w 0x12a4253811307ca 0xd641ab805c930f 0xd662aa8ac886af 0x172564c5d715ad) (w 0xde41bd8291027a 0x288c27e4ad78616 0x2db637487fa9447 0xe52179c2f31451)))) (q (q (q (w 0xf6e1ed843d0812 0xefc1e0800b0071 0x2fe61f68a7497d3 0x1f5a60ac36505b9) (w 0x199a618c00b001e 0x22dc2a64c379306 0x30fe5fa8034987b 0x1602620c3bf0071)) (q (w 0x2fa42a84c4387da 0x17be2f7861c988b 0xb7e06982f705bd 0xce404681ef063d) (w 0x13c427788108c3b 0x31260d782c6988f 0x11ba626c2ab0fb5 0x26f461284771312))) (q (q (w 0x3146146837e9313 0x30c2109c69d0425 0xc041634c31801a 0x270634e89c098a7) (w 0xd8602c805b06c1 0xe5262ac1610661 0x2ca44834c57881e 0x240c486890b1212)) (q (w 0x316651d852e9653 0x256a62dc29104b5 0x31764b389530d66 0x244447e829b0259) (w 0x21ec458895711ce 0xc8e62c8322825b 0x257262cc1c30d65 0x2c6451b8c35986a))))) (q (q (q (q (w 0x23dc0d288e0946f 0x2c6462fc5330c02 0x318e28f853c98c3 0x3d407b81390175) (w 0x319601f89228273 0x246c633c159123d 0x31a6632803f124a 0x23ea635c69d0c69)) (q (w 0x16344b2401f803e 0x65a636c85912be 0xec50e4c6f8452 0x6b60d6825a943b) (w 0xeba638c4090c69 0x4c40644098812 0x14a406c029075e 0x24d44b6895910da))) (q (q (w 0x31d642c865c98e7 0x26764af899d12c9 0x25b44b3851900a9 0xe1a63bc961126a) (w 0xd416d43878386 0x31ee272800e98f3 0x6c648f81b111f1 0x1394007800b10e9)) (q (w 0x2aae0058aaa98fb 0x19d263fcadb11d9 0x163c48f4c818ba6 0x2f4c4b1458f923a) (w 0x320e498894b12aa 0x248447d829d063d 0x241c1c388dc990b 0x321e4a48945128e)))) (q (q (q (w 0x239260fcc1f11fd 0x7e490896b003e 0x25a2644c6051109 0x1512641c95d1906) (w 0x322e2438481091a 0x253a30ec29d0c39 0x24d44b3895917a6 0x239a5e9c96112da)) (q (w 0x257c4888957176a 0x2ae655c8818991b 0x2a647cbc300b9 0x196c4ce4b7d96fa) (w 0x2a8a648c7a5140e 0x31b46484aa3852a 0x324e20783ae9923 0x1fbc4ec866f12d5))) (q (q (w 0x23e457088f6992b 0x163c32d4c9795ba 0x12d402e458f992e 0x326601f8924992f) (w 0x256a64dc2270b0d 0x254264ec9530ba6 0x327664e85c90b86 0x244264fc00b0239)) (q (w 0xb82650c92306c6 0x28ec42e4ca383be 0x25a4487859310aa 0x31aa51dc92112ba) (w 0xd92652c5eb051e 0xb6c16c803503b2 0x2bce58f8af283b3 0x45c02e8bfd00e1)))))) (q (q (q (q (q (w 0x8ac2c14ca7821a 0x32a608b80708457 0x23e2655c2210b05 0x30c2656c91f15ba) (w 0x1a14446800d0986 0x215448444c38016 0x215448f4caf9236 0x32be65785c9121a)) (q (w 0x161a658c2770aa1 0x1ffa659c58104f2 0x243a533c88514ce 0xc2459f4cb58546) (w 0x227265bc37906fa 0x4d45ba4cb989fe 0x185c120860e826b 0xd401b88148483))) (q (q (w 0xa2e145825a902b 0xfac5ad4b758442 0x1f4102837c96b7 0x32be657866c840b) (w 0x23e265dc09f0069 0x305265ec91f009a 0xe1c46c4c159022 0x77c16c4387925a)) (q (w 0x1d403884c2997f 0x32cc3034cc180e6 0x31bc00646078b02 0x29fe53f860098df) (w 0x25b2661c22f0661 0x3222662c9650b86 0x331e039807500e2 0x32664c223032d)))) (q (q (q (w 0x1542637cc6f03b6 0xcc2665c4370876 0xd343334ccd8232 0x334664e866c999f) (w 0x334e4b08a7f12d9 0xd3466ac6930ccd 0x12b4193858699af 0x2e342528cc299b3)) (q (w 0x316662c87e299b7 0x1e9c5038c751339 0x327433688031002 0x2c924cecb1919a6) (w 0x32cc0074cd38d06 0x1725adc31716b6 0x31c610f827918e2 0x3376216843b0c69))) (q (q (w 0x3c66e82490651 0x31c266ec0150466 0xd1c1948cdd04e2 0x12b408983170c92) (w 0x31c6014839116b6 0x17466ec21f18f5 0x1e8c3dd857499bf 0x255430085930ba6)) (q (w 0x2c641cb896912ba 0x2d7c4b583290422 0x16c658823299c3 0xe3c00a832919be) (w 0x2d7c67086210226 0x2d6c18b84ad18e2 0xa2a638c0290722 0x32c61a4828b843e))))) (q (q (q (q (w 0x217266fc69f196d 0x31e4ae8963018e 0x337a670c21f0651 0x3c2b0828d09aa) (w 0xc5c6388b5f09ca 0x139c0148391095a 0x2d7c1a68cd516bf 0x258c2c680c698e3)) (q (w 0x337419440c792ba 0x2d7c18b805d06a6 0xa41c884ad0226 0x9dc13c855099ab) (w 0x337e194823319bb 0x338e28c85c30f5d 0xd3466f4ce58b1a 0x335402d8c710ab6))) (q (q (w 0x2d7c5ad838f002a 0x25aa5afc0290722 0x31c61bb82f51476 0x3a66ac55f052e) (w 0x1a7426b837d051e 0x217419088fa99bf 0x239451d859305e2 0x25ac490896912ba)) (q (w 0x1f41718cd50aaa 0x113c1cb84c719be 0x4c4328131062e 0x2d7c1c88b5b095a) (w 0xa34638407d8052 0xc8626384d7001e 0x1584190869f0409 0x2194098844f072e)))) (q (q (q (w 0x2d6c18b807d0026 0xa41c884ad16be 0x31c4b5407d89ce 0x1a041cb8693098e) (w 0xc5c5ad844f0cce 0x4c5af807d095a 0x257a03ec0290722 0x1f425340c78a32)) (q (w 0x12b203ec0290722 0x334c0074205901a 0x1e9c62f432189d6 0xb64096866d1006) (w 0x194c31a85bf116e 0x1914272800f051e 0xc4426383970d32 0x31cc2ac84091632))) (q (q (w 0xe445ad83170642 0x190c03e85530052 0x164228432180fa 0x4c1c88321075e) (w 0xa2c02e43218052 0x9c41bc428b9762 0x2fbc47043af8652 0x217447b440990ba)) (q (w 0x10263fa87a70812 0x32444eb444f98ea 0x11464ad89490a32 0x257c4998ce31299) (w 0x5a4228844f09d7 0x10c636854501f2 0xccc2ae8c77197e 0x191424283af0176)))))))) (q (q (q (q (q (q (q (w 0xe5c328864b0ca6 0x11421c7c38f0026 0xccc1bb81690646 0xa345e98b19133a) (w 0x31b41c785570616 0x2d6c03e839718f6 0x44c18b8321098e 0x13540148391095a)) (q (w 0x94467432189ce 0x3a191c93311ce 0x18121c7c4d709b2 0x13a4007444f8876) (w 0x1dc102445189ca 0x31b42758964840b 0xe44102845089d7 0x23f2102c3210052))) (q (q (w 0x81425343218646 0xa41c8807d0c86 0x8165d8832c80fb 0x1f2191c353134d) (w 0x70c62e407d9926 0xe464718953121a 0x12ba2aec50906f9 0x2572406c00f0232)) (q (w 0x2032432c955114e 0x88c10f80390776 0x25fa111c4af0236 0x16c55e497f8236) (w 0x269e1f3800e933b 0xa1e367871f050d 0x624ebc5db0d9d 0x279a51dc00f06ca)))) (q (q (q (w 0x22442434abd8bca 0x3176068849096bf 0x12bc4488481090e 0x2f1c55e8a3b0232) (w 0x270624589c09477 0xcaa638c4b1192d 0x2d346644005800a 0x9340024c758692)) (q (w 0x50c20284c498f7 0x93419584af18e2 0xb62648c11b1346 0xf8402e4c9385c6) (w 0x325e25484a70226 0x181a524ca490cdd 0xe54303c5810872 0x93c1944cc987da))) (q (q (w 0x2ec4195424f8692 0x337e1f9805c99ab 0x338e19c829d0639 0xd2673c1110951) (w 0xf442b940cb8196 0x33ae226893499d3 0x2f225b0c1a516c1 0xbc416c4bc98bb2)) (q (w 0xea42d1852e99db 0x22e125808a99df 0x261a125c3e50829 0x2be429f4cf1908e) (w 0xc4017853e95f3 0xf94258841499e7 0x176c59d4cf58b56 0x1f467a41c18382))))) (q (q (q (q (w 0x10945b44cf78b56 0xa3c61d837c99f3 0x26646474c3b8bca 0x33ee3da8ba8991f) (w 0xb3a67ec03f1231 0x2ec45b442cf8016 0x6b611281ac99ff 0x34062d18a6919dd)) (q (w 0x62e0c585a514d1 0x2e345a283e51761 0x13a4116800a9a07 0x46c6488a0f0662) (w 0x27cc62187dc9a0b 0x25742e98b909887 0x31c44c34b9192aa 0x342608984a89a0f))) (q (q (w 0xa4c11381af04b5 0x116c67a4d0b869e 0x1740bf86d899eb 0x1f467a8d0b084a) (w 0x343e08984ae9a1b 0xfb45e38abd1019 0x344e01a84869a23 0x1b62686c69d1a19)) (q (w 0xe0268ac69d02f6 0x31aa68bc3090302 0x2e9e0bd8509174e 0x2e268cc03d079d) (w 0x345c5ba82c716fa 0xc0434e83571a2a 0x6bc149805700b6 0x6ac112825a96eb)))) (q (q (q (w 0x129c40e8b5e8357 0x2e212dc99d0952 0x1b6468b82c7174e 0x8aa36cc3010d3a) (w 0x545fc4b7d8bca 0x2df65be800c974f 0x26ae4d58bf9978e 0xc7436481270d4d)) (q (w 0x2cec33585db064a 0x119c38a81870312 0x4c425446a78c7e 0x1b62364cc710a22) (w 0x339c3ee46d9955e 0x26ae67a805d1356 0x89c60281ab0fb9 0x1b0c4eb866e99cf))) (q (q (w 0x132c26687b519f6 0x33d62d68d0a93af 0x157c2638d0d1475 0x28ec2c580529477) (w 0x28ee4b4893112aa 0x11dc23780af1505 0xa4c1a48ce699f7 0x2622685cd110abe)) (q (w 0x34361d387a513c2 0x34343d8880104d5 0x2dac36186cf0bb6 0x2622135c517014a) (w 0x16943fa87a70f06 0x1334680805304d6 0x9ae1d385170996 0x26624c4cd0b1a0d)))))) (q (q (q (q (q (w 0x189431385ad0d92 0x9ac4a589890c4b 0x20f42638a3b11f6 0x24c44aa88ad10ee) (w 0x1b645ba462792d2 0x1b260d7829300ae 0x109c15481530d4d 0x61c0c48b3b0cd6)) (q (w 0x26f4237871508ca 0x2adc3a087510553 0x1fd43f787a70f06 0x131c0f384930d92) (w 0x145c4568877107a 0x157c49883a712aa 0x96c11a82ad1242 0x189c4b484c700ae))) (q (q (w 0x1f463889aa84b7 0x2adc3a182a88d93 0x200c40087a70f06 0xaa236cc3a70a2e) (w 0x1e9c3c18ab70e82 0x1b644eb87f50fde 0x145c68080530b4a 0x2e9c36442a9874e)) (q (w 0xaa44a584c704b6 0x25a43138921055a 0x21dc45689551262 0x124c2af81e7107a) (w 0xab4154894b0c4a 0x20f426381e70926 0x24c44aa88ad10ee 0x189c49089690abe)))) (q (q (q (w 0xaa656e892084b7 0x1aa436380af15fd 0x26f42338465033e 0x1e9c3c186f50ea2) (w 0xa7428b82a90fea 0x20f443b88ad1242 0x2942d287f08553 0x189c12d88fb0552)) (q (w 0x255428b8931074e 0x176c64a425b92d2 0xaa63618ba90d9e 0x25544ae861b12d1) (w 0x17fc4b880a48c4b 0x24c412d86248bff 0x189622d8cf684b7 0xc0434e835706f1))) (q (q (w 0x18ec04d4627852e 0x25fc621409b8ea2 0x341a364c66d0b7e 0x4ac3a646d989aa) (w 0x1b644a5865f09f6 0x162c36488070f3e 0x1e945038cef0a5e 0x145c1d388ad107a)) (q (w 0x33d418882ad1262 0x1b266828c428257 0x19b42df8cf90b56 0x4ae4b4812b1002) (w 0x11dc19980a318a5 0x281c4de81990cbe 0x24c41d387a513c2 0x162c5e346d98a2e))))) (q (q (q (q (w 0xbcc06c80531022 0x21544878c0914b2 0x4ac49086d91002 0xe32095c9691262) (w 0x1d5c15086a90766 0x1b1c3b78bd507b2 0x2945b5819f0d86 0x1e9450389bd19de)) (q (w 0x1b22179c3a70a2e 0x25a449880530b16 0x81c0e98810871b 0x323c020825508b2) (w 0x5fc0bd818100ba 0x189434e837f06f2 0x11da0e9c2f5052e 0x1fd41548783015e))) (q (q (w 0x34040298add0b4a 0x16fc1c6892106ce 0xbcc400866d0ce2 0xe9c269812b11f6) (w 0x255449889690a2e 0x124c41e8877115a 0x4ae2b1825b0abe 0x21542df81d3121d)) (q (w 0xfb443c41d38cda 0x2ff417a884d0fba 0x19b442a85bf121e 0x2e444b442a98b5a) (w 0x20da095c25b0256 0x140212dc98305ea 0x23ca179c0850102 0x11721b3c919053a)))) (q (q (q (w 0x339a1c6caa3178e 0xa4c2d48d1106a6 0x12dc2d4838c86a7 0xe362df84b3108e) (w 0xae405786f117e1 0x119435381870d56 0x11bc59d80950c7e 0x2adc3a1853308ee)) (q (w 0x200c40087a70f06 0x243a04ac5170cde 0x25412dc36304b6 0x13341a98921071a) (w 0x12cc11a894b0996 0x79c24984b7108e 0xe9c4568877107a 0x30da04ac931098e))) (q (q (w 0x129c15cc3e50b52 0x1f7404f8486871b 0xe343108ca717f2 0x12a425383e51122) (w 0x16a42af8095181a 0x2564aa812b098e 0xf66423849f1935 0x1f1a1a9c35319e1)) (q (w 0x11dc5dd84fb0252 0x201c3c180870f3e 0x252c15488031002 0x211c25c84b3046a) (w 0x20f42b186590c12 0xe32043c3a7115a 0xd4c49080870d26 0x157c49880950256))))))) (q (q (q (q (q (q (w 0xaa61aa8b688253 0x92c5eb86231885 0x1f41ec82a907ca 0xd7c5bf424b8b52) (w 0xbd4333837f1772 0x74c4878693052e 0x92c49085a910aa 0x13545dd894a83a7)) (q (w 0x1bd45ea87c50b4e 0x21dc41e829d033e 0xe9c4de852f048a 0x1e7c32388fb0f4e) (w 0x21c0e98803100e 0x145c094824b1242 0x158c04a89551262 0x4ac32c855f0c12))) (q (q (w 0x34244cb8cce810f 0x2d1c49640958d22 0x32dc63d41299256 0x211c14984b30d26) (w 0x1c520e9c4b706aa 0x11bc4388d0d030e 0x1e9c3c18ab71502 0x206451b88031002)) (q (w 0x2aaa122c3a71632 0x128427284e90646 0x91412d892103a6 0x79c25b8847046a) (w 0x25544568877107a 0x4aa0e9c95d1262 0xa5c65b4095812a 0x74c2548693069a)))) (q (q (q (w 0x191c67d88fa846b 0x74c04a8234848b 0x2562af812b010e 0xbd4254881d05b5) (w 0x25f412d890f00b2 0x8d649085d31032 0x1c543838c210ead 0x165c1d98d0d0352)) (q (w 0x21744328871030e 0x1e9c55b8a81137a 0x248411a88031002 0x20f458c81e7012a) (w 0x25744aa88ad10ee 0x21c0e98931074e 0x91204ac55f0256 0x165c4568877107a))) (q (q (w 0x2a044de885d030e 0x1acc40187a70f06 0xe9c04a84c7168e 0x25544988b190256) (w 0x81a043c08712ba 0x1d5a04ac301035e 0x4ae3d2872917ce 0x1bba0d4cbb106f9)) (q (w 0xd7c64f41d3801e 0x12b418b8cd91966 0x16a45e382b90cce 0x91614e87da846b) (w 0xb945da812b0f61 0x92e14d8517034a 0x1a82154c227065d 0x1b0c15ccbd5189a))))) (q (q (q (q (w 0x21e043896a862f 0xc8e426806f1981 0x2eb21a9c1591291 0x89c602438d974a) (w 0x169e34a866687b3 0x18863ed877f14e5 0x11ca043c0870ab5 0x33401a46238a5a)) (q (w 0x1a9e1f68b5a8c4b 0x2c5a355c17f0a21 0xc5a043c08709ce 0xc7c18e81250312) (w 0x11dc2d2863f08ca 0xe9c4de805308de 0x33bc3f787410f06 0x145c32f87f50f4e))) (q (q (w 0xc5e4cc8bc68313 0x12ba18fcbdd0fe9 0x4c464f46b3880a 0x3244038413182b6) (w 0x1b6620984a68d93 0xdda377ca950cb5 0x28fc4a947078522 0x2c006898e8e2b)) (q (w 0x1f1e1f587e88f8b 0xf443eec51f10d1 0x8fe21c823e8fe3 0x206603c80770c05) (w 0x10e421a839500e9 0xf9c08e84ae90cb 0xfc2434c0790026 0x21c2ad497f886a)))) (q (q (q (w 0x129c0aa84ae810f 0x156e17288fa82ab 0x262649685d31269 0x263e240889102a9) (w 0x114a4d5c489143e 0x31821fac3f50ef2 0x243b24453874e 0xd8c17481fa8013)) (q (w 0x191401f41fb8076 0x28de1d38c2c93af 0x2c1c012814b1165 0x18fc27d81c10ce2) (w 0x1e643d888010f4e 0x34344de86b509a6 0x145c68083a704d6 0x263c241418b8316))) (q (q (w 0x263e0c8803684d7 0x249251dc2eb1569 0x14c4974a5998ce 0x14ea540cbd302b2) (w 0x17044b0485190a2 0x2b44e14ab5993a 0x2c5e20985bc9387 0x2d6e4b285c912d9)) (q (w 0x31b45e98a8109d5 0x129c4488c8a9503 0x1e0c23b4b698952 0x32b41d380ad0fea) (w 0x1b4649786d111f2 0x145c0ac80551269 0x2dfe328826a96eb 0x21a5c8c3a7125d)))))) (q (q (q (q (q (w 0xbac45e4b7f96fe 0x1ebc4a74ba585ca 0x18fc35a4bad926a 0x31fc45f83a7004a) (w 0xfc5c088d7122a 0x1b942374b818a2e 0x2f5e01f891a978f 0x24d4474802511a1)) (q (w 0xe9c5e34bdd91fe 0x2fc6205863897cf 0x4f60a1813d0701 0x13125f8c41317e1) (w 0x241a09ecbf1027a 0x23cc46e89470496 0x145c5f34bf9929e 0x19142468b8097cf))) (q (q (w 0x195c09e829717ae 0x145c4e14bfd8c8a 0x2b6c46b88bf1202 0x2f5c24083b1007e) (w 0xc2c17c830d0caa 0x2ac3228b7f17fa 0x4cc05c49c38d32 0x4d440e409d813a)) (q (w 0x12a42538891090e 0x2f5a05cc9c30d32 0x2e4185830d1702 0xe9c53f40b98c8a) (w 0xb245ba86d08267 0x123413546d18172 0xb9c056860c84d7 0x24344658cad0672)))) (q (q (q (w 0x1b440ac8af311f2 0x259a368c0b914b2 0x191413586d116ea 0x2e9c19146d18172) (w 0x303419149c3933a 0x24cc3d7858b1386 0x2e44b2896d09d6 0x69c5f98a828647)) (q (w 0x4ac575829f03e2 0x2004402872b0dea 0x2444173897d1006 0x9ac46780ad0646) (w 0x2d6c47e8517053a 0x21ec458896d12ca 0x31a436889231082 0x1520f8c0b90c8a))) (q (q (w 0x67c60e432395da 0x2b45f682c112ea 0x29f43c9826b118e 0x2564450886b1062) (w 0x246c14e83390e56 0x1fe43cf864511ea 0x1fd43c187ef13b2 0x2e44ab89530e2a)) (q (w 0xc2c63441f183e2 0xd4c4a7426b860a 0x7c41a9c94d128a 0x2c3405c826b0172) (w 0xe0412b850a8173 0x83c0c88b35036a 0x202a0f8c297041a 0x22fc48a850b85d6))))) (q (q (q (q (w 0x26ac05c46d191ae 0x202e18686568173 0x195a418c69b091e 0x26ae24788a1861e) (w 0x4224e1c8b70419 0x9143934a7f8dd6 0x10bc22e4a83857a 0x2fe44a2442f8c72)) (q (w 0x2bb62c687ae95b7 0x24aa05cc6430171 0x25144a9895115da 0x86c0d18d0c95db) (w 0x277c40188010ece 0x166c2ce83a70cde 0x277e2e485170f5e 0x2b722e5c5cb12e9))) (q (q (w 0x2e12440c29d1102 0x56c5b24b5b84b2 0x272e03d89ca82b7 0x314211dc1df0475) (w 0x16d45514b6585ea 0x2a8e29c8ab48b6b 0x8d204ac2910129 0x119c04c42358d26)) (q (w 0x57634e815c8133 0x140a3e2c00f0f89 0x15f438d45038d16 0x130e00784c28afb) (w 0x29e2143c083050d 0x1a740f8471b8fca 0x1f9e3f38bfe83e3 0x382220c4ff0881)))) (q (q (q (w 0xd445e540e189fe 0x13fe3048aa286a3 0x31f204cc2a10131 0x1c6c0da4a7989d2) (w 0x16740d389ba8e37 0x2a8e05784709377 0x1e8255ac7c10de5 0x2dd6005800f001a)) (q (w 0x118631b84610c61 0x7c618581f10e71 0x19ea5bfc5591141 0x2c944194b818d12) (w 0x2e82419c6891702 0x343c18b4b858546 0x17e44f34ba187d6 0x2f2e4ce8b16974f))) (q (q (w 0x20325fcc3ed0b11 0x13b43648bfd87da 0x1b2608c8cc300ee 0x8ca5ffc16f09f5) (w 0x128c196424d849a 0x16f458b89a8865b 0xa9c152826c8b7b 0x9b63c186f508de)) (q (w 0x60a306c60d0cbd 0xcb464d413b8276 0x26a612c85bc865b 0x30162408891094d) (w 0x15f65e5857d094d 0xe1e55f83871255 0x29e255ccab9114d 0x29e627284e9001a))))))))) (q (q (q (q (q (q (q (q (w 0x13a423d88111549 0x3274576447b89ca 0x2a0658c8c771502 0x2a962578af10951) (w 0x251a1c3c3870721 0xe464a489290dee 0x11ea38ac71512ad 0x14d223dc2fd1452)) (q (w 0x11ec53c4aed92e2 0x14a23dc2fd1452 0x12ba53cc9031706 0x3641b24af19916) (w 0x30762c988f69813 0x4b649983a70259 0x142a0c5c1a50315 0x239c4998c218c7e))) (q (q (w 0xc86467832111fa 0x107a616c29b0049 0x107e1f684510bca 0x1a6414b85590c71) (w 0x104c21e87eb0982 0x190c262840b081e 0xeec25784a70226 0x1bc408881507ce)) (q (w 0x213416c847b1452 0xf9e17c82db01b2 0x261c2098b8d019d 0x33e67f805b07ca) (w 0x2be423e8a870879 0x103c229892a881f 0x115c3fa87a7156e 0x2ec4408865f07ba)))) (q (q (q (w 0xdfc1bd828f0666 0x2cfc0dc8a810d32 0xb640678b1918f6 0x2ee416d80d90642) (w 0x33e1f3864305f2 0x2cfc1bf86991501 0x9cc13b89e70662 0x33c2728c15116e)) (q (w 0xb6c06c82d91772 0x33e322864305f2 0x12bc5af83ed0069 0x3302190c4c50226) (w 0x2da45e58cc91a0a 0x8121f3c3ad019e 0x1c44068233080a 0x103e03c80770232))) (q (q (w 0x1a6414b85590279 0x1eba22bca81087b 0x11ee4b289330a2e 0x2b4c4b385171759) (w 0x2b4c4ab447b88f6 0x162c2df847b12b2 0xfb44c6858908f7 0x130c1168d051982)) (q (w 0xb9c56144c186a6 0x23f448888cf0fd7 0x205647e89110536 0xf9e1f3857d1a05) (w 0xc2c0678b69087a 0x33c5b484570c86 0x336a21ec6430616 0x130c26089e708f6))))) (q (q (q (q (w 0x13a427284c706a6 0x83c682898e88af 0x107c2468041041a 0x115c39c82970ab2) (w 0x11ee21e86430616 0x9dc0e68b350651 0x104106820f1022 0x1ce414b8559091a)) (q (w 0x13a423d830b1502 0x1914321843d09ca 0xc861908b68839b 0x190c22b864307cd) (w 0x2bc4688803887cf 0xc8619083e50b56 0x2e841d58c8b0009 0x26746828321002a))) (q (q (w 0x30b43ca400596d2 0x1e2c3d087e30f22 0x32190c875091a 0x34143228321157a) (w 0x1427284e9083e 0x190c0e680cf07ce 0xf9e01c8d12800b 0x107e32180051501)) (q (w 0x14fc45381c311c1 0x197c53c87f5156e 0x24aa21ecb1918e6 0x4ce21e89510266) (w 0x23dc470818b1259 0x2ae441a886f114a 0xccc099445798e6 0xa3c5f88653075e)))) (q (q (q (w 0x13141d883bb001e 0x31ec1f381131916 0x2da44ce8c91081e 0x190c096841f0d32) (w 0x73406786450622 0x22944ca4133800a 0x229a20fc83510de 0xda420f8a7115b2)) (q (w 0x115c1a0833f06d6 0x2b6c6398a79087a 0x29c44b88452887b 0x105c21e89511256) (w 0x13141d883ab07e6 0x2da463d81131916 0x190c322812d0156 0x1418881cd019e))) (q (q (w 0x2ca2099c133002a 0x1e7c6438c8d070e 0x20144038ab715d6 0xe1e5e98cd11006) (w 0x1e2c3e58c590f19 0x2b54336443d8fae 0x115e1998c7308a7 0x12141bf80cd0305)) (q (w 0x9e423086510ca6 0xcac147834b0662 0x11ee34c811b0016 0x276462f83a70251) (w 0x197c3fa87ef0f4e 0xca41998b1918e6 0xc44096800d0452 0xeac23d843c8253)))))) (q (q (q (q (q (w 0x9e422b83288757 0x11fc62b443d8b7e 0xf8405d80f5095a 0x2ec41a583270306) (w 0x194432983af06fe 0xa3c21e827d08c2 0x7941d5801308a2 0x1a64322812d0252)) (q (w 0x131c27284e9070e 0x33c18880430266 0x160028643039a 0xb0205dc2e71431) (w 0x32844ef40cf815a 0x255c4b689651266 0x13dc67589668253 0x1fe44ec879f195e))) (q (q (w 0x2b7452c412d8fde 0xd4c094812d0e2a 0x9dc13d8bf88253 0x4a442682d903b2) (w 0x131c13584c31502 0x1405c84e909ca 0x270a094c0ab0c86 0x156424684610082)) (q (w 0x1a641858739052e 0x24540c588d6825b 0x33f4411885b1126 0x2f5c6328c99007e) (w 0x13a42728129025a 0x2ac32180050172 0x2ff2002cae70c8a 0x1c2094c07700f2)))) (q (q (q (w 0x4a408c8c911986 0x4ce14d81928253 0x6d20c5cc71192d 0x2d2c338419384ae) (w 0x7c44d58040839b 0x4a20ecc6970ab2 0x147c2ba41e589b2 0x16c258898683e3)) (q (w 0x1a5c2ac89aa84af 0x9f64c4892a84d7 0xca2160c11918f5 0x12c46388bb10446) (w 0x304c26a8c051122 0x88e00284d50912 0x1411184d50171 0x152c21c854c800b))) (q (q (w 0x10d421885488173 0x153445b85488447 0xeae57d892c870f 0x12e441d82270659) (w 0xcb625b8355108e 0x76c0ca8ccd0a9d 0x30f453343558a96 0x27cc2fa800c8863)) (q (w 0x10f62ab8b548873 0x15342a4827b0c09 0x3401c843088a3 0x4a43158457801e) (w 0x341f3447b9922 0x4a431584c1801e 0xef44bd44c39922 0x14fe3258378877b))))) (q (q (q (q (w 0x30342bc89f307cd 0x142618bcb094e 0x194422843e79922 0x32441f38c410902) (w 0x256a261c0050c86 0x1b4a1d5c9470756 0x1aa45b38ad30996 0x24a442f88951206)) (q (w 0x14d401083a70742 0x276404c83ab0a32 0x1fec05f87a70ece 0x197c24187f50fde) (w 0xec402084eb091a 0xa342df820d18ee 0xc2c59885571362 0xccc1a481b70e36))) (q (q (w 0x8a40ed81990652 0x4646448c6f04ba 0x6140558c7b01f6 0x19141f38c6d0986) (w 0x152204cc0050c86 0x19440ee83ad10ca 0x123406d82f905b2 0x1e41e08481090e)) (q (w 0x143218c910132 0x1ffc08989f68133 0x324423d85df1332 0xe1c1c9803881b7) (w 0x61625384a90232 0xde01b80390a99 0x3c14785eb08c1 0xdc0c2899d081e)))) (q (q (q (w 0x3244002855301b6 0x3206dc6990c86 0x1ea406d8a5b0582 0x26600280990aa6) (w 0x129a06dc6b31539 0x9765bb83eb1796 0xb061f585f31369 0x36e08d80db1345)) (q (w 0xfb400785f50fe5 0x95c0f28c91006e 0xd2604c8643000a 0x1fca0f2c64303c9) (w 0x18aa1d6c7ff07da 0x268c1ec800b16b6 0xeb42a18c1287b3 0x95c68381e507b2))) (q (q (w 0x141a480990c86 0x794094843883cb 0x24b2094c0050c86 0x6ca0f2c92f0b86) (w 0x1a6c6588bb115ae 0x12c4638880d0b6e 0x36c01c81850726 0x190c00284510c8a)) (q (w 0x335212bc1290132 0x16c6588c890232 0x36c0d98cc70316 0x95c2db85570c8a) (w 0x2643218129000a 0xc2c020820c8367 0x95441881b7041b 0x19141aa82750652))))))) (q (q (q (q (q (q (w 0x340ed822918de 0x76e00a8aa50232 0x6de0db8255075d 0x76c2ab864b0ca6) (w 0x2a9408c800d18de 0x26409480050c8a 0x160a094c1b3002a 0x341c0d9c2270b5a)) (q (w 0x29443e741db8bbe 0x2ec414a8ce1001e 0xdc0c2818b0962 0x76c34b855301b6) (w 0x36e00280990252 0x296c00681191549 0x154c0ed80db002a 0x36e04c80050252))) (q (q (w 0x1e9c29a82b10de9 0x6161e08c128253 0x26604c800501b6 0x232c471850b125d) (w 0x9dc13c854a81b7 0x9d4139854a8317 0xe3c005803683b7 0x934198403789b2)) (q (w 0x9365f483868453 0xcaa12acc41070d 0x8b42c484a51352 0x152212bc62b0bea) (w 0x1c5a1a4c4370876 0x1c5c12a43558316 0x2641a48c890316 0xf0c20a4255800a)))) (q (q (q (w 0x2ec42db802909aa 0xcc419484a1094a 0x32240c58255002a 0x95600280990692) (w 0xe5425283e10409 0x337438b438f99ba 0xeb626a8098872b 0xef40078c41071d)) (q (w 0x2a9c5c8438f8026 0x10243b389d90756 0xccc32f87f50fde 0x32241ca832b0762) (w 0xe3c663811b09ca 0x131c1d68c7709d6 0x1f463685570132 0x1432282550b6e))) (q (q (w 0x32240db8c6e80fb 0x1f4325865309ca 0x9542ab80990c8a 0x3203ec643000a) (w 0x11e4682887504ae 0x6de1a48387077e 0x16f417c83270a7d 0x1f1c0f0858904a6)) (q (w 0x332c219843b16ee 0x94e32182570aae 0x5c12ac44d1625 0x2c5ba85bf0f8a) (w 0x74c4428685001e 0x13540db825704a6 0x1404c807d0c86 0x6dc160800c836f))))) (q (q (q (q (w 0x190c04c800504ae 0x924119407d80fa 0x264274807c836f 0x1f5428281a880fb) (w 0x6a62f5828f14ae 0xd240d4800d006d 0x9341aa8320806f 0xbe409683bf0c8a)) (q (w 0xe1c01b84790cae 0x154c34c80990692 0x3201bc00500fa 0xd2401b812d94b6) (w 0x1404c807d0aa6 0x1de03b8228806f 0xde04c84e9006d 0x179c2a7407d95ce))) (q (q (w 0x129c09b88688133 0x17d459941a9895e 0x141a4825c83a7 0x1a1c276867a8453) (w 0x2662a98098849b 0x2072129c4e70cf5 0x5541f88aa500b2 0x25742c9896882ab)) (q (w 0x258c12a896884af 0x97663689311296 0x1522160c17915f9 0x45c55243218782) (w 0xa4c0d7820e822f 0xa4e2268b02835f 0xe2a193c6c91555 0xce448f435582da)))) (q (q (q (w 0x4721c5c96511f2 0x47602c83e100e2 0xe3e03c83eb1595 0x166428b831f0cb5) (w 0x1464122431f92aa 0x74e2ab81d2872b 0x17f21d5c4e715c5 0x1bdc48a43ad89ce)) (q (w 0xf661d88afa877b 0x17f433e85f91905 0xf9e27383ab1066 0xeb61f383ad0009) (w 0x2e21f3c3a71261 0xef448e440983a2 0x16441418610877b 0x103e0e38b3a8507))) (q (q (w 0x103a219c19503c1 0x2c260440f8b9a 0x258c02a8930886f 0x20cc1d589690a32) (w 0x2cdc193443992ba 0xc9e1d583ad0872 0x16fc1d58b0504b9 0x180a12ec4e71682)) (q (w 0xeb45a0825d1066 0xc9c11f8b4084bb 0x2d2211fc4e704ba 0x258a12ec23f09ce) (w 0x25a45a085bf063e 0x20cc12e83b10756 0x131436c858084bb 0x283c4c0838f0222)))))) (q (q (q (q (q (w 0x1832088c5f707d6 0x3174240431f85ce 0x444555825d13aa 0xeac11f83ad064e) (w 0x4741f8411189ce 0x2c5528acb0016 0x139c512800f001a 0x44403e8005075a)) (q (w 0x44412681110d0e 0x4442738005162a 0x7c2088c2530d16 0x20ac318411d8422) (w 0x524168423f8b5a 0x170c45541498296 0x98411e83cc8297 0x8a463b4187830e))) (q (q (w 0xf6449a42298c86 0x74c63b423d890a 0x8a411e80d106ca 0x1cac09988d10ece) (w 0xce44a78add0fea 0x244c39c896712da 0x249432180ab1662 0x195c34d8005006e)) (q (w 0x34421b42298616 0x33461f423d8906 0x29c05789e4849b 0x94e0d286b50a46) (w 0x17212ec4631285 0xfc2130c3571892 0xed44bb42d18446 0x190c4b643278766)))) (q (q (q (w 0x11ca1d5c599071f 0x147428d81a71316 0x166429785370c76 0x259c321896d0136) (w 0x1e9c45a887f108a 0x11ba04dc6e10f06 0x1e9c4de43ad8c76 0xeb63c186e1075a)) (q (w 0x8a42468c0311a1 0x156423784631286 0x26c1d681a511d2 0x2bda04dc6e10f06) (w 0x26c4b543ad8b36 0x241c26489048137 0xfe4093874c879b 0x3a221bc65b0cbe))) (q (q (w 0x122424144398f66 0x76c52b447b89be 0x12961d3893283b7 0x13064a085931275) (w 0x2442261c86d12d9 0x13244a044e79706 0x25c45f744ed92da 0x44445a45058cb6)) (q (w 0x112c4a0453f9132 0x287437b444b874e 0x12122a1c3a7089a 0x12041a4838702ca) (w 0x11fc0b283868a9f 0x33409680348afb 0x38c4a0403581a2 0x89c1a240cd894a))))) (q (q (q (q (w 0xbe463c459180ae 0x16f6007800d0016 0x70c44685530861 0x271439389851712) (w 0xe43218685034a 0x1dd41b182cf05ca 0x30c4007800b001a 0x4e201cc5bd15d2)) (q (w 0x142c35d830d091a 0xb3c156803306ca 0xe401b889b08c6 0x2dd4006800f0016) (w 0x4e62ac89f48073 0xcc09c80390155 0x2044007800d0016 0x20a43228c4e8067))) (q (q (w 0x226c23183a7178e 0x2c28b8b750222 0x264446800f001a 0x3443a40338066) (w 0x115a01cc00f0016 0x25cc34240998016 0x1444d84630c86 0x2c01980170132)) (q (w 0x19445ba800d001e 0x36555800b8072 0x1502007c9fd007d 0x5e51e85d90846) (w 0x291c005cb1d0015 0x2aa2019c6871436 0x1c1450040398f02 0xb3e1d388c08133)))) (q (q (q (w 0x28421b2c69b0cad 0x155c02644238612 0x9bc33844318aa6 0x1ac42b426f8cda) (w 0x3222bc02d005e 0x1fba2a0c4f109de 0x27fc09745bd8e0a 0x1aa41e984968bef)) (q (w 0x1102152c2a5054e 0x13245b3844184de 0x16c2088a748bf3 0x92414c4411802a) (w 0x25a4229896a8533 0xc5c41d8b168bfb 0x4dc2f98b770fd2 0x283c1f584e5094e))) (q (q (w 0x7b60f68486862f 0x192e2f585e90019 0x34c2428bc10905 0x123432b4653891a) (w 0x155411c4685861a 0x10042c046b383ae 0x177c2d586330d77 0x15e62bc85488d93)) (q (w 0x1c403a80730019 0x155414b820880e3 0x1d62e1896280e7 0x1812104c4910905) (w 0xa340ff854b0172 0x219422840b986f2 0x320ffcc410a92 0x249a228c5f30bea)))))))) (q (q (q (q (q (q (q (w 0x1c5649e86d98896 0x2a44417471788c6 0x15e238dc965127a 0xe1a203c40707de) (w 0x15f424043878692 0x120426d8579890a 0x1a74355457d877e 0x1dd6421865a8d57)) (q (w 0x1e0632d8a31105d 0x1723c5c29b0fd5 0x93e195824f026e 0x323c6c4c915a5) (w 0x289c33d8b1109e2 0x1e5614d8be68f23 0x11d23d0caa9125d 0x1e0c37a89bd0562))) (q (q (w 0x112c49e42b18f4e 0x24cc0ac892a8897 0x132438a47b3925e 0x196c3a6865e8e2b) (w 0x1e843c187f5160e 0x2eec65c883912ca 0x1c542258039157e 0x1f1e2f98b7a8f8b)) (q (w 0x161e2c184350b0d 0xa8e15187df1711 0xe7e352839f1325 0x1f2e2f185e50019) (w 0x138627084e30019 0x126205ac0b500e1 0x2c7400644e38e02 0x13da380ca471436)))) (q (q (q (w 0x19ea1aac4fb06aa 0xadc23947cf89c2 0x1f5e147837e8fab 0x14520afc35d02bd) (w 0x57c4f447df8916 0x1f8e0ac88de82bf 0x93e2098b5b049d 0xe02209c59311c1)) (q (w 0x18c23f4c1810d3a 0x3202139c27b04e6 0x299448a47eb86c6 0x4dc19547f39236) (w 0x17bc27082688ff7 0x286050807089c3 0x236c4788c2d1185 0xa5421745ef924e))) (q (q (w 0x17be2f789048fff 0x235445e850b1205 0x276c561480d91d6 0x237c28588c69023) (w 0x12ec4c1482991ea 0x20a6414892a9057 0x1bfa11bc2371171 0x311c2274833853a)) (q (w 0x22fc41288ec889f 0x1e45804835922e 0x2092227c44f0c0a 0x2b416747878f0e) (w 0x17b2421c47108de 0x142c47344ef89de 0x144a2f6c93311fa 0x216e03c817b09be))))) (q (q (q (q (w 0x312a2f6c5ed119d 0x142c46e486586c6 0xe9c2cc850490d3 0xe642e788488a0b) (w 0x1f3437e84970cda 0x2a8c61280cd15c2 0x1d244ec873308de 0x1e643cb8783140e)) (q (w 0x17e2399cabf0f36 0x1e643fa82bb014a 0x1e0c0d289d90e62 0xb943bf878913c2) (w 0x243447187a10536 0x1ccc4b2883910e6 0xaee27a87150f8a 0x23a22fcc3bf0a91))) (q (q (w 0x253c46889350a86 0x240a2a1c96112ce 0x242c486890719ca 0x181413a820c8e67) (w 0x155c20481d10a96 0x8360388111000a 0x10f42a681d7089d 0x542ab8c410bf2)) (q (w 0x56002820d0222 0x45a05ccb350171 0x2bc203cc01300f2 0x13a403c41178446) (w 0x2fa41a4811680f3 0x1e60088079001a 0xd8c3d383bd123d 0x16fc2c78a490fea)))) (q (q (q (w 0x1401b83c10a92 0x31dc39984eb18da 0x1e208bc1110c86 0x5400285571662) (w 0x2e410741d7851a 0xc2c2ab869b0082 0x308c0c183768173 0x2cd40da8057017a)) (q (w 0x15e18580110c8a 0x2e402b8041041d 0x155c088830b03ae 0x540088645000a) (w 0x151c64584a8802b 0x34230813909d2 0x12243d4813d0082 0x1a6418587390aae))) (q (q (w 0x144518b31052e 0x7fa00ac643002a 0xa40e881d500f2 0x1ce408885f90a96) (w 0x155c00a8b31091a 0xefc0aa4057800a 0x131c2408483022e 0x13ac02b85bf15a6)) (q (w 0x8a439c8b3118da 0x190c418848d0c8a 0x142ab8111006e 0x6140aa4057802a) (w 0x1e626a857d143e 0x8e24680d10045 0x64c0da805b085d 0x2f654785368173)))))) (q (q (q (q (q (w 0x197c0b6833f0881 0x27643cc87f509f6 0x20943bf89e10f06 0x45e43988390992) (w 0x33c48681990889 0x1fd4306872b05ce 0x247c1c58cad053a 0x45c49e8005006e)) (q (w 0x190c4b2892f0082 0xab44b388cb015a 0xc5c0e9800c822f 0x8e002802300ae) (w 0x25945b38a7114c1 0x14e45988643121a 0x118c26488a910e6 0x2c6c486413d93b2))) (q (q (w 0x254c28b87db0536 0x1dfc3c187f5027a 0x24f423189670f42 0x2cb208bc1170046) (w 0x25bc4268c4108fe 0x4f617f848d177e 0x25220aaca070cbd 0x5b62ab81171062)) (q (w 0xe9c15d851d178d 0xccc306418588c6 0x6044e7837b0146 0x24f40c289490d36) (w 0xc3414d892f006e 0x243447182e50086 0x32f44b28967009a 0x23e40b6864312ce)))) (q (q (q (w 0x1a1c01bc645027a 0x256c6368a3682db 0x24bc4b2816d136e 0x2a5a01bc643006e) (w 0x148a0b6c29b034a 0x17720c2c9cf0146 0x25220c9c06500ce 0x5c1434117822e)) (q (w 0x20040fa81570382 0x70c38887350f62 0x1ae05f806a802f 0x1ad43fa82af0cbd) (w 0x145c1d38be70562 0x2594231892f12a6 0x23e401b8005127a 0x1a9a01bc6430c8a))) (q (q (w 0x8cc0ad85af065a 0xb6c037809f00e2 0x4d414c824900ba 0xd341d7837906f6) (w 0x230a04fcaad142a 0x11b20adc8c50992 0x56c5e841b582fe 0x232a0adc8c1118a)) (q (w 0x286c3e741c1806e 0x197c46741d78d16 0x46008811e83eb 0x1c2009c013023d) (w 0x46c038408f811e 0x2ce05980708237 0x1c206bc0d700e1 0x43c0384115822a))))) (q (q (q (q (w 0x43e15680aa80e3 0x96a03bc11500ed 0x122c5df411f8c86 0x7be0f78ce283ff) (w 0x14c4297819f073d 0x190c490420d83e6 0x18fc09542239246 0x29c15f42298c76)) (q (w 0x133460542338542 0x13944d381a884b7 0x77c0ee8a6b01ae 0xdb20d4c0d9000a) (w 0x1e643fa865f04b6 0x1e0c338826f0b46 0x20d4264878113c2 0xb6c16c81a9122e))) (q (q (w 0x2f7c45f80ad05f2 0x24044118893124a 0x248405586451232 0x1fd437741a98446) (w 0x20d4535878319a6 0x77608880d301b2 0x193c24184f10bf5 0x2ebc0ee82db0caa)) (q (w 0x248448081a90c8a 0x2bfc48a41a98446 0x2ac5ef88bf015a 0x24840d488030f06) (w 0xbd41bc41a99202 0x109c13286ce83bb 0x60417b837e8447 0x67c114838484cb)))) (q (q (q (w 0xa1e321892284eb 0x1ce43228c7f0d69 0x1234321892314b2 0x118c28b8915074e) (w 0x178433c42a1922e 0x246c5328593123a 0x248c341891508c6 0xaee00289170c86)) (q (w 0xa1c2318a950fe5 0xaee00289170576 0x1415d82a11235 0x23b457986208543) (w 0xb2448d84630a2e 0x245c15088bf0c8a 0x76452c42ff800a 0x190c47689230da2))) (q (q (w 0x245c48d84630c8a 0xa8615082bb000a 0x6a615082ff0351 0x23b4056878315fd) (w 0xbac01342a18c8a 0x24742ef8bbd11ae 0x2bfc3c2899f14e2 0x190c491865b0b16)) (q (w 0x191447680ad0d32 0xa843fa81a90aa6 0xa8624688bf122a 0x22fc4808c2d1229) (w 0x195c46b830d05f2 0x191434c873911da 0x6a615081a90aa6 0x6a448f83231229))))))) (q (q (q (q (q (w 0xbe41b241a9850e 0x60434e8422850f 0x18cc34e881a8543 0xaee2aa8297177a) (w 0x177c11c823f112d 0xbfe0d48920847f 0xc5e51e85d9101d 0x1b0c1d681a70a6d)) (q (w 0xd961e08480865b 0xdb665d81610025 0x5861b681610021 0xde40bf829500b9) (w 0xdb634e835706f6 0x95a1c2c5931191 0x233c1cfc2eb0156 0xe7c20943bd91ce))) (q (q (w 0x95a1cfc3bd070a 0x2f7c12b43bd8c8a 0x23f4204c2e509ce 0xef61cf88e7077a) (w 0x3072213c5931259 0xef41cf84130812 0x164c4a3410f821e 0x43e0878256873f)) (q (w 0xef62c985a5083d 0xd2204c0d3138d 0x117201ac3bf0782 0x3441c3442f8816) (w 0x10221c3c4850902 0x4b406b440985f6 0x10f61df83c101b2 0x15c220c03f0351)))) (q (q (q (w 0x1116088864500fa 0x179c58c84631101 0x1a0c2ac858b177a 0x196408884c110b2) (w 0x13042648418889f 0x1a1431c843f002a 0x15642c582970d32 0x196422784c310b2)) (q (w 0x10662c98950802b 0x540878c2b0825 0x50426240158cb2 0x104c28583848283) (w 0x192c06c8a0c889f 0x118632c825710b2 0x196416d82f904ad 0x12162a9825688db))) (q (q (w 0x196423680d70bf2 0x11862308aa110b2 0x13ae26d84df0019 0x10f2236c0d908d9) (w 0x11b411d82e1090a 0x10f623088590cb2 0x54230c6451839 0x95a00ac65904ae)) (q (w 0x11b642c86591866 0x15c424480790981 0x154c21e84e705ce 0x21643228c1d0622) (w 0xe1203cc65904ae 0x541cf80791062 0x216432c82570aa6 0x21642a98830802b))))) (q (w 0x2b0a03cc65904ae 0x1e243ed87310a56 0xb9c056882f0efe 0xa6c2318079070a) (w 0x191403e8c1d0982 0x540d4843d09ce 0x3cc65904ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16711991515),(3,99135717566478937183559705),(4,180876240035876),(5,1153061709051183278),(6,13825851550),(7,9371954896377572671547),(8,981874339568910491),(9,981891931754954907),(10,1053969314787205179),(11,566250962322759596926608412179355490615302),(12,1035949973911912598),(13,684577933243072517),(15,9372063014105919160488),(17,136903895883929),(18,328791913211961369),(19,13134410574043881480212),(20,1614018),(25,17114800363),(26,8892375605648502759575),(27,136905305038960),(28,23690174537),(30,145138219417609),(31,1144037462735388731),(32,1245321),(33,1376393),(38,1080956278068961333),(39,15089778950057228369924),(40,139104127639741),(41,68726725337161),(42,68727060840521),(43,136904902926505),(46,13691617436),(52,14942214005766452543494),(53,11437661400033671946278),(54,98966986522773),(55,101167352062115),(56,873801142919995547),(57,8892371076208338976932),(58,1117024657506951275),(59,1053948977983275167),(60,1053969321498222701),(62,16711901371),(67,136355080093915),(68,1071986469458370723),(69,11476992165),(70,1711436585125765173),(71,13020446739),(72,1252017190694215701),(74,815246651652620424),(75,1270064574820999191),(76,124828527693225132896772178),(77,1896155089556021301),(78,10403119253),(79,9445872508398961361079),(80,873787398487720084),(82,208915598319661),(84,93091900048575592447320089),(85,2039860),(88,10182836931263069331474),(89,873797844385079445),(90,873797844385112213),(92,633898146455044637641749602466),(93,314470017726169984386585640985),(94,563009331613106212),(97,84626873656075871471214600),(98,1252017190694215698),(99,138554169589859),(100,873787398823288983),(101,873798943896707223),(102,186933889941628),(103,11363464594523139899417),(106,106663500832919),(107,106664910143639),(109,8855193843688383594549),(111,208915598368813),(112,520014602124716410713876761488625781227524),(113,22817759300),(115,1720444883556900943),(135,1135035760232996921),(136,2089179),(138,873801142920011931),(139,76775977105064727164092469),(141,986394983572717723),(142,13356212885382383886439),(143,76473450340096064543514683),(148,127243427452557489923858453),(149,15385025941027131113508),(150,8892375605648972603550),(151,11437553315291949621270),(152,927843789497966747),(153,1387141674270367769),(154,140749837672603),(156,1121528809709158536),(157,1008910231185637528),(158,136904701304985),(160,1135030266232406165),(164,11437233557518980227103),(165,1630372891680661578),(166,210015244001311),(167,190221820583962),(170,27985420348),(171,115463853326510728799469599),(172,69827377897575),(173,106394327572168921458925592),(174,9335137999664952705249),(175,77380587593328784301293728),(176,119857237680279),(182,3984938117768413618217),(184,1297054836638056472),(185,1297089471455674396),(186,8389492804),(187,9445746398265827885232),(193,1008894837821505688),(194,41376785366574509057480306965950668841),(195,459394102711345189),(196,2535556238169735465810572362170372),(197,127558852403371),(198,13577312605487772573765),(199,93997598262078939068661795),(201,13503521126143666995231),(205,1342130966160039973),(208,7748194934382456952470509958856710),(209,180327491051527),(212,16711630906),(213,71335294173751263377039523),(214,71335294173754012357468323),(215,72846340749793457857699976),(216,4868238872977289136348878684438548),(217,1085498367852109997),(218,77380107905922524700573853),(219,1053939631262097570),(224,136905304703000),(228,10847144907794660253730),(229,1333096279584350225),(230,4686036004055584063548),(231,1585336894333083728),(233,1121525515335098537),(235,17114685665),(236,1121528813467369641),(237,9445818460808339390639),(238,1153024870982221993),(240,819750800968704162),(241,1035923583082487970),(242,1080992561953103944),(245,1711436585461309493),(246,8301926641564237709462),(247,14056981968208919961642),(248,13355938164705535516714),(249,1769969080590188548),(250,1711506407066927128),(252,1333096279584350215),(253,42540184240299690497366575717697265689),(255,123709957791897),(257,9150666055327893995705),(258,112162736783514),(260,1117015867789607062),(262,65305546098163960627262069445190795268),(265,8892344074404938490016),(269,22012264465),(273,117572131562575955409108998),(276,1878046678104580132),(277,8781713157804248031390),(281,1387139475112755219),(282,1139543212648267995),(283,102764893457844474495803432),(284,1085496718383702182),(285,1040440927611838622),(286,999917878357901465),(287,77380144844453266469634219),(288,1657386792661942317),(290,1860040527677186101),(293,4685954936510895005737),(294,8781690601870007148695),(295,15906611387),(297,111625245496812050555611237727774586224644),(298,4612194985665668849737),(299,138555110015085),(301,1585336894332592153),(302,139652607492179),(304,7527100343922078220436),(305,1720444884227596335),(306,1153045211947335833),(308,140204713058526),(309,1121528813467279513),(310,127254089670632093171892228),(311,210015244501039),(313,9445818463007429484711),(314,229251932921891),(318,1144042963648503880),(320,136905304801392),(321,13577312605488443400233),(322,1369121227842879528),(323,1121523865665339575),(324,1369155862660481064),(325,8707782039930974535836),(329,13577366650333441040457),(332,1080961229026320552),(335,1387139475112747028),(336,132506252026009),(337,29621708125842119395303462),(338,65969957269496895192327180553950380036),(340,1058449279075852442),(344,15532599907911801012277),(348,1022656044101540738214270124036),(349,8892402629997193945257),(352,846773498311598233),(358,1039908020416364322709259640882),(359,10201112600),(360,8634121188616904990914),(361,72846599242925462586622112),(367,12282282137),(377,23623114769),(383,1523770),(394,101167352111267),(395,14094924830806597451855),(396,12101392913613734617113),(399,37781145719973126774923284),(400,130857454854351),(401,8389533769),(403,17115291237433247915540746219387142148),(406,7870456373679777930733653311225860),(410,12765570287405265018909),(413,139103993028781),(418,1139541563380416668),(420,127558852796623),(424,102816619602077),(425,9372081028507381792864),(426,58488323967010290121948762367489785860),(427,13691756725),(428,9335137998565105336489),(432,1135019818724311220),(434,127008492945615),(435,1008908583192756275),(438,1085491218946130101),(450,1053925884077907992),(451,1044962121640099993),(453,9298239979326844829757),(454,38387453497865138430500917),(455,139654687867004),(456,1603413424444538976),(458,1860045475479511093),(461,195717969240100),(462,22817644611),(463,1053965466496508000),(469,1144051203006406765),(470,14315182367881767813124),(471,1153024871250722991),(475,1468216364308684866),(476,1468229558850871362),(478,579393721339162456438645964828),(481,131956429430990),(482,129205167055002),(485,6815701749346197538292087801585689),(486,8265123229804727623734),(492,1477290086768582729),(493,8781650092016235233475),(499,2031685),(503,119860459299015),(506,14315177857138872139851),(509,1053954476615459010),(511,1612349146650714147),(515,8744815164409612288203),(516,127005875314841),(519,1612350795918270511),(520,8670893063630996660410),(521,1053934680170930216),(524,1053968765031391334),(526,14462675240287337824262),(527,579387977797812130688010534940),(529,1153054007100702873),(530,112162871140533),(531,128651249950792),(535,123160135082190),(536,9187528014422650347573),(537,819750801170038951),(539,940872211556024814508978601988),(540,12580931677442910879752),(542,1053969318679650413),(544,9372067508909453508776),(546,136904902967515),(549,1135039062123167817),(551,579406718878354991368140038197),(552,131407411994782),(553,572025879535534140),(555,1396215943801511943),(558,123159329751244),(559,131955422773452),(560,1121524958465204276),(566,1148548762567680109),(573,136904298455190),(590,856739739813442738857416294421),(594,16912449605),(607,138553499295962),(608,1135035763588440154),(609,1144052859521712237),(616,1603343596931948585),(617,4685936919366223913033),(622,17114800353),(624,140204713058529),(625,1724930340436983834),(627,1135035761172521014),(629,15101321390),(630,9372081016405639307359),(631,140754603090127),(639,1144042955796766823),(641,1148541614870200496),(642,563012080727662633),(645,369335305175900185),(649,77380107905923624212218016),(658,231454378844210),(659,1896077572711030825),(671,8456454161),(672,17114587310),(673,76775645036649802561159294),(674,100065961246871),(679,127558852739270),(685,1116991667460038697),(686,9445746397165510951088),(693,1715924790650994720),(694,2089185),(700,1044962121640165574),(707,129758144356522),(712,1139541563380555949),(723,1139540463198109884),(730,1139543212849496237),(731,138554573168874),(732,1387141124380196893),(734,3121499),(741,970579147049783329211019296774),(758,9297969753451719000146),(759,8043600170236867969114),(763,93699720585582987004280887),(764,130857454854339),(766,9372081032897374175292),(767,68726657818669),(768,1603407919570575428),(771,76775645045663053291012295),(773,1085497268340842698),(781,68726658228297),(782,4612172441275964235802),(785,1531283802192912404),(786,106663500783767),(787,1085491218946105513),(789,1062978720179380399),(798,107605761446326966176481300),(800,237501088940082),(805,132507192058014),(806,1474612),(809,9372067508911601016985),(827,8892402629997261234345),(834,140754200363161),(838,572025879535271996),(848,14351864145614343290884),(849,1603350194404778057),(850,14499438098204019703812),(852,14647012050793696116740),(853,8892344075504718577821),(854,14794631044877875544068),(855,231452701007907),(856,27985420396),(857,1085496718316200105),(858,53881573244964),(859,127006881472551),(860,3547433),(861,1071986469458550989),(864,3318025),(865,14315015698961427202052),(866,188181697009966716149051817988),(867,14610163604140780027908),(868,8892389116999288594608),(869,14942204997467551956996),(870,15495535255487798001684),(871,14351918195407746891782),(873,14610172612439680614406),(874,124825206662251983023669283),(875,130869835760325128897200163),(876,138553095757914),(877,127243058301481241373081635),(878,3252501),(880,17046683717),(882,187473309876274),(883,3514649),(884,3547417),(885,3186971),(886,3219739),(889,233103042428978),(890,231453774987314),(891,195720653922377),(894,1711436585461260333),(895,235302065684530),(896,17181958379),(897,3547451),(898,3383643),(899,846777896626626720),(900,11437553315291949621286),(902,24764194929),(903,138665908974841367788668502024),(905,3449129),(906,9298239996915473981535),(907,138554573013075),(908,3219755),(909,76171182054723317257437204),(916,3416373),(917,3449141),(920,3547445),(923,3449143),(924,136905372663977),(925,3547447),(928,3383611),(929,3416379),(932,3416411),(933,210015244394575),(934,269893900405549592242462785540),(936,1603350193397932105),(937,193137688850243785514731831302),(938,17114800366),(939,229254751731762),(940,3219787),(941,3187015),(943,3252551),(944,486442641329258546),(947,3449161),(948,3481929),(949,3514697),(951,3187019),(952,8519572712786697987837128723267588),(954,4612172458870298001482),(957,4169446090902021226537),(960,68726725238804),(961,3449173),(963,441402794818551833),(965,1387138925356941337),(966,4686036005156035502171),(968,17181958375),(969,1720444884227678255),(970,463915846495297589),(974,3023201),(975,3514721),(976,186933083766875),(978,3416421),(979,3449189),(980,132506722296015),(983,4169459615997574783049),(985,1135039062928777288),(986,208915598368797),(989,3383659),(990,3416427),(992,3481963),(995,129208120107174),(996,3187055),(997,132507192090782),(1002,12544155302679160463397),(1003,1153054008107458720),(1005,227055728476210),(1006,13355951675504417628234),(1007,9445746396615687798937),(1008,140204444532860),(1009,8486258948471169884200),(1010,12080996517),(1011,500914421684394360923036200985188322295812),(1012,8892344056810604724377),(1013,115457101728133599696740407),(1014,11363757331797856657449),(1016,13356357002219727183975),(1021,121508652867741),(1022,38387564232380472663433271),(1023,77380144848956865627390125),(1029,1153058409375531161),(1030,6715425583132381429814),(1032,13171227499348166475801),(1034,93096586089093694495883300),(1035,24785488329540690105483284),(1036,1080995317913796767),(1037,15034097867),(1038,102265051635863),(1040,13577312605487772540976),(1042,186923084062745),(1044,8486313014208498548818),(1045,139103322218685),(1046,633897843965326331745379377305),(1047,22817759252),(1048,136904768757913),(1049,1927594522087743541),(1051,1139543209493856425),(1053,139104127639708),(1055,1071985916615409820),(1057,186927177941045),(1059,139103053766828),(1064,33249260510078235318992904),(1066,1720444882952609847),(1068,131957099831405),(1069,1153053461103444127),(1070,195720318378052),(1072,945879890288338208386951086135),(1073,122060287697055),(1074,38388006895682099278700597),(1076,67706044436818649296576537),(1080,1612358492768493606),(1084,1085498367852232860),(1086,8892402629444485013660),(1088,563003834994483253),(1092,819723859242139702),(1096,15436701895),(1103,100617059377302),(1104,9445854489604351402137),(1105,132506654728361),(1107,1612358492768493638),(1111,569483248557709473859642834972),(1113,23575750731575332442406918),(1115,131405465313438),(1129,1121527164602491046),(1208,3121509),(1209,68727060709449),(1210,14462598659850004201478),(1211,1582191371073917402547305542893572),(1212,2089281327771555914135819929124868),(1214,1720444884026351671),(1215,1076488967493869762),(1217,16980213949),(1218,3383607),(1224,170849024859902946555495235588),(1225,14499483139698522718212),(1227,139104396091548),(1228,132507057873052),(1229,441402795825184788),(1231,3481957),(1232,486442641933279282),(1234,3481959),(1238,1630371791967707210),(1239,1085496718316355754),(1240,1121523314097201315),(1241,1630365194897940522),(1242,1071985917487964323),(1243,140754603040999),(1244,59380205314121),(1245,1603343596663513133),(1246,195719647010852),(1247,3383655),(1248,1085491220154286233),(1252,4685954936513512489010),(1253,932356736383549611),(1254,98959737905157),(1255,9187491959788853690504),(1256,11400367093718708535338),(1257,195719982514212),(1259,1144051209583525947),(1260,3383679),(1262,3137865),(1264,3416405),(1265,22079488068),(1268,139103322218668),(1269,187473981096004),(1270,196268329041940),(1271,3514709),(1272,235850747641876),(1275,1058467972921188506),(1276,101167351906343),(1277,120409812099222),(1278,12282405014),(1280,104579020214680094220443730),(1281,1751954682080706564),(1282,3137845),(1283,3416445),(1284,140754603090151),(1285,186924291891220),(1288,1153054008107409568),(1289,169883070087230),(1290,16980074650),(1291,229254751510547),(1292,38387453335714659312222246),(1296,187475256262750),(1297,4685968444013859700768),(1301,1612358493171146790),(1302,196819964190790),(1303,1612358493171146822),(1305,229255489929266),(1306,23891599365),(1308,4611956265194912890916),(1309,29621376075438294430982169),(1311,25502392433),(1312,12349530135),(1313,229256563671090),(1314,495455339551465542),(1316,572025879535648830),(1317,1860056472475123774),(1318,93696436745360302324047897),(1319,195735887355940),(1321,12102145102714717872198),(1322,84627500836372126210662420),(1326,70126220762173494508462216),(1327,4686036005152813965367),(1328,562167573919715776909369585446283225726982),(1329,23958536260),(1330,59380540784713),(1332,23958888556),(1334,1076482920313839767),(1335,8486326528306989777046),(1337,186922480082969),(1338,8707921659766498492578),(1339,508967238213836873),(1341,7343049350197241128486661276581930),(1342,1720444883153936415),(1343,14351972229807048187922),(1345,242661032893111665791353634836),(1346,1603340847549096009),(1348,210563859537958),(1349,13577312604388260913200),(1350,13577312605488510935113),(1353,209464213651492),(1356,210563725279268),(1357,3984938117769621577753),(1359,12550840490),(1360,1071983718196240547),(1361,186922480082973),(1363,1720444884228071518),(1364,22817759305),(1365,136353267695774),(1366,16980074666),(1367,25502916733),(1368,1860040527677153333),(1369,1612349146650828835),(1370,199567937781810),(1371,3449191),(1373,33249260510079333622521897),(1374,132506923262127),(1375,1585329197751713865),(1376,13208364209366475661353),(1377,11363446580124630417433),(1378,130857655943277),(1379,16644915299),(1380,117572721930475793989894150),(1382,25502392397),(1383,563003286043983904),(1384,209465488818270),(1390,208915598368821),(1391,563009333626552370),(1393,17114833118),(1394,1013413282533736601),(1397,3481969),(1398,1715930838233284644),(1399,1071984270166532259),(1402,4685981958111276711986),(1405,1477242806694649926),(1407,22817611796),(1411,1891580569482674205),(1412,572025879736991806),(1413,140204444598494),(1414,17114800350),(1415,68727060840484),(1416,140754603008175),(1417,563012083211141200),(1420,15705358435),(1421,12282306713),(1423,102266795630643),(1424,53881573285924),(1425,441397848358428713),(1426,140754603090095),(1427,12282224793),(1429,140204712976559),(1430,127005875265686),(1431,11585127268431583174682),(1432,15503646889),(1434,103915929772194),(1436,4612194985665668546608),(1437,196819964190758),(1438,1769960285570908164),(1439,123156108107928),(1441,210021687222382),(1442,129205234262179),(1443,1720444883825385566),(1446,103366643736739),(1447,486447589735604274),(1448,12080865429),(1449,129205234262191),(1451,1153045212282880157),(1452,4612194985665668710460),(1454,1711436585461702716),(1456,1603350194001715241),(1457,13577366650332568428592),(1458,1153022121666224288),(1459,1720444883153903647),(1461,208915598319645),(1462,3121433),(1463,14647124667723489001476),(1464,77380144799411771899748512),(1465,122608164495519),(1467,1062978720179642575),(1468,9445579743636118282393),(1470,8892393622246505341086),(1471,9445854494552153727129),(1472,17114734814),(1474,4685914399168258334775),(1475,255040736181485135105280311300),(1476,11437260581316170539046),(1477,14499618266382263214146),(1479,2842965),(1481,180324806475784),(1482,195718640074773),(1483,11363446580124630458393),(1484,4058747612061388652585),(1485,22817685581),(1486,1873567271356948535),(1487,188180185373013794954013704196),(1489,3456766604104390090580079209756419800803966982),(1490,819738698890780713),(1491,140203504656559),(1492,21103076649220553042591711637287256068),(1493,123159329734855),(1496,13691756731),(1497,4685981958111478136905),(1498,13208440772759499759657),(1499,11363460092572981370921),(1500,12349530265),(1501,1585320401457225801),(1502,9445818464107210014889),(1503,122060287697049),(1505,9445818464107209818285),(1506,38387453497865138430525490),(1507,53881573244978),(1508,3969705527225974416872624966460180702058037252),(1510,756688303839051797),(1511,11437553315291882373142),(1514,1751945887061426180),(1516,12282175638),(1517,1499289),(1518,9371756729746557222962),(1519,16711606425),(1520,16980328538),(1521,68727060840516),(1522,14093884491596093153335),(1523,56630352355378),(1524,1040440927007817886),(1525,1085496718383702214),(1526,1720568580225638479),(1527,1603340845535633449),(1529,1657386792662081613),(1530,130857387450534),(1531,12101424440460393652249),(1533,1387141124581662749),(1535,1585320401456832537),(1536,93694038668630720082337819),(1537,186921876103193),(1539,195720318099492),(1540,113261980008599),(1543,1720444883556614191),(1544,125736254805352517990801458),(1547,1720444884026318895),(1548,1720444884227645487),(1549,70124486750212318741995656),(1550,1053941277240696884),(1551,9372026982009962094644),(1552,328791913279070233),(1554,22817447955),(1555,229256563482677),(1556,94569275646117),(1558,328793012924915737),(1559,8389484612),(1562,1117021365884412015),(1564,12282355881),(1565,77380144844449417642082479),(1570,8781690606268322168990),(1576,1153022671422038176),(1578,102815747006615),(1581,8707709974640019710116),(1584,107603032057855374236033092),(1585,1612349146919657510),(1589,8892402629996791333040),(1590,138554573144173),(1594,102815948374179),(1595,1144052859925250174),(1602,94909827262577441050689562),(1605,1121518366294982811),(1609,12282282041),(1613,1062978718233223341),(1614,1080992568865448047),(1616,9297996782744386895935),(1617,127005875363990),(1618,8892393620048757522607),(1620,986394981894971547),(1621,1071986469458272429),(1625,129758144315567),(1626,136351656140851),(1629,106663500800151),(1630,8855274923878597517424),(1631,127005942538415),(1634,9372081028500267327595),(1641,140204444623023),(1642,13691740314),(1643,1139543212715376827),(1646,127006881996971),(1647,11544002637),(1652,13356357000570459742306),(1654,12282405030),(1657,196819494387719),(1661,6896207452681233808441435662368772),(1664,8389410893),(1675,9445746379021354344601),(1676,99141657449598617896943640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c3cd87831049 0x73c03e84c0839f 0xe141cf865904ae 0x1964261825708c2) (w 0x19642468256839f 0x6a403c81cf1016 0x162c317843f002a 0x11b442c82570aa6)) (q (w 0x95c42c86990cb2 0x1a6434240158cb2 0x196412b88590aa6 0x118c3118ac280f3) (w 0x139c173829b015a 0x95c3228c1d087a 0x73e39587830cb2 0x133c1b48b6b0779))) (q (q (w 0x1fd4401866d0cde 0x307403c8385039e 0x95c2d184c10c8a 0x130c32581450b7e) (w 0x139c42c80150bce 0x6a203cc659087a 0x16fc12b897d00fa 0x216400a85e70986)) (q (w 0x1e432c843d09ce 0x43c5cb8412802b 0x200c395807900ae 0x191460e829b002a) (w 0x196421e84e704ae 0xe144188444802b 0x95c2a98079002a 0x2a00ac65910b2)))) (q (q (q (w 0x3182005ccd309de 0x11d43c2899f0c8a 0x9ac02189cf0146 0x1e61d3830d08c6) (w 0x2a087c0150831 0x216412b81cf8d32 0x1e422743bd8cb2 0x19142138c1d03b2)) (q (w 0x13042648463073e 0x541de84c3000a 0xef642c865904ae 0x118c1c2850b084d) (w 0x95c00a80050982 0x109a1c2c4130cb2 0x14260885900f2 0x1e632c8257002a))) (q (q (w 0x216403c81d90709 0x1e660e865904ae 0x5a42df843f1445 0xa5c5088bbd0c72) (w 0xe1634c85590616 0xe142098b23084d 0x21642c58079073e 0x130423183bd1632)) (q (w 0x196412b8015000a 0x73c42c4015983a 0x196412b80150986 0x5632c82570c8a) (w 0x218a03cc1a50e1d 0x7bc56e438589be 0x22ec17488ea83df 0xa6c5a743bd974a))))) (q (q (q (q (w 0xe9c4f888328827 0xca40d444198a2e 0x172a213c3330672 0x134326443d8b9a) (w 0x70441288f8887f 0x177c2c14445927a 0x275c0d4423f847e 0x1c5c238444f80fa)) (q (w 0x118632c87f50f06 0x4ca236c3a710b9 0x191460f44858672 0x25942e0895e8983) (w 0x16fc3aa44c392ae 0x3274273c967099f 0x13c632288f889df 0x148e49585c11259))) (q (q (w 0x148c2618b1900a9 0x13fc4ac405589de 0x259c26884c08987 0x974370846e8983) (w 0x23a426087ab13de 0x13c2260c0550aae 0x170c4718a6916c2 0x15463685570982)) (q (w 0x2c2c58885408983 0x130402a85bf0d0e 0x31c4dc89328983 0x130663684c11282) (w 0x24b4322850511ed 0x13044af895b11c2 0x10fa260c0550aae 0x6a408889610c8a)))) (q (q (q (w 0x154260855700fa 0x33146368a68887f 0x13be21f84c10222 0x238c2778b610155) (w 0x10fc66285570b86 0x31dc02a84c10222 0x15632184c10222 0x36a21fcb2b0a81)) (q (w 0x170c49d44c1806e 0xc8c0f244ef927a 0x7962e1864312be 0x19a43228c1f0982) (w 0x2cc403e84ef08c6 0x15c38d44c1993a 0x130465e838b18da 0x191460f80ad0cb2))) (q (q (w 0x13060f281c10cd2 0x12141b1872b0599 0x19640d4838b0362 0x704173829b015a) (w 0x20bc2b286e48363 0x1f427784630f02 0x1304486829b0362 0x191460f80ad12b6)) (q (w 0xa040f281c10cd2 0x79627381b183ca 0x7940d884cf0985 0xa0638b884283cb) (w 0x195c2a484790cf5 0x16fc0d88c770d0e 0x15602a81e50c86 0x244c47f8c2d11d1)))))) (q (q (q (q (q (w 0x6c426e893511a2 0xc3417c830b060a 0x1d542a141e580aa 0xc3418581b10b7e) (w 0xfa02ac1e500aa 0x10c4e741b18d36 0xd84128805d027e 0xc340c0837f06f6)) (q (w 0x79632288fe827f 0x244a128c0d108f5 0x2b405542cd9562 0x392182c9e108ee) (w 0xbe417580ad1482 0xec18286e30156 0x396474893511a2 0x392012cc210049))) (q (q (w 0xa6c5ee40e58dc2 0x39448980ab055a 0x2b7404d87f481cb 0x1f432281a911fe) (w 0x2941728252860b 0x19143fa88ff159a 0x250c12e8aa90f06 0x21fc09e8913060a)) (q (w 0x24d407288b5108a 0x23a432186e112da 0x97459180aa81cb 0x3944ac80050a2e) (w 0x2522072c8e9126a 0x24e2129c93d0992 0x94c26484ed02b2 0x24c0f9425386a6)))) (q (q (q (w 0xf5a182cbe308ea 0x1d6418283f70742 0x9bc2e7815112ea 0x1fd43c1866d0ce2) (w 0x166432d87ef13b2 0x122c1c243058932 0x34c17081df001a 0xd862ab883086a7)) (q (w 0x2f321c5c5551779 0xce414e82bd0fda 0x235417388b8857b 0x195a1d0c2ad077a) (w 0x20f44bb43bd8616 0x1a7413243f790ee 0x83c0c880b884cb 0xa5c2ac81390c8a))) (q (q (w 0x259a05cc30b0d32 0x24d407280b90646 0x1234321804112da 0x3920c8c0e50e72) (w 0x28fc1c744798e72 0x259c49a809b0fea 0x39204dc1e50322 0xeac54d4191877a)) (q (w 0xc1c18788ff11a2 0xb320f2c93501ca 0x2a6c3d188d11772 0x2ac4b685990d46) (w 0x11e44b381e50c86 0x1428b825d0912 0x79649a809b12b2 0x155c34d84890321))))) (q (q (q (q (w 0x26e04d80e503ca 0x31aa072c3030fd1 0x6460bd85090f96 0x220a0f2c2630509) (w 0xb94175888f027a 0x184c1d886b684bb 0x1ae43e883c903ee 0x1eac3d687a50ed6)) (q (w 0x22c42cc83a717de 0x190c0d288a9112a 0x1fc04280ab0aa6 0x8e2166c8ad0106) (w 0x190c45643078372 0xe3e1668238861f 0x694041807f03ed 0x266408984068757))) (q (q (w 0x224c19789af0b06 0x6e41d58711184e 0x222c18788b1071e 0x20fa197c2cd0bbe) (w 0x1c4461388930696 0xd2c18383aa8697 0xc3c45882cd065e 0x1c42183c5df1116)) (q (w 0x8e40dc83ab02aa 0xb3418788b10666 0x4d40b041559116 0xbe434c82db026b) (w 0x224c19588ad00fa 0x6e41d58711184e 0xc3c45882cd0472 0x8e40c5819503c2)))) (q (q (q (w 0xc1c44582cd03ce 0xb64447415582aa 0x7dc17182e50372 0x1fc3e987130396) (w 0x186444581a50106 0x2140aa88a90b32 0x55618788b10106 0x22b20c5c2f31139)) (q (w 0x5560aa81cb8c8a 0x15430a85270fa5 0x107c04180851152 0x124030804500be) (w 0x7de0aa804700c6 0x2b40748b6d0cb5 0x154c34c86851106 0x2042c9825d03ee))) (q (q (w 0x11402f841f00fe 0x11c031804900c2 0x3a60aa81cb1116 0x22b407486431161) (w 0x22bc28b8b2281d3 0x18c022804901d2 0x225402f8061008e 0x2ac002889908c6)) (q (w 0x1c3430c40e981d2 0x22a404180850b32 0x21607488ac8107 0xbd404f834d106d) (w 0x1c6038805c81d3 0x18dc0bd84590019 0x20a0aac69d06fa 0x22b404288870e72))))))) (q (q (q (q (q (q (w 0x2aa041c30f1162 0x1e0c0e5c8ad1806 0x12343cd8883112a 0x22b427a80830316) (w 0xb9c21c81ca8107 0x1fe03f8081015a 0x2252040c8311159 0x223c040888300fe)) (q (w 0x2274322888b1662 0x21444385570106 0x564457407f915a 0x18c022804900fe) (w 0x20602f8061008e 0x1a6434280410171 0x22b404088a90ab2 0xc3c4588085110e))) (q (q (w 0x1ce40ac88a88103 0xc3c45880810912 0x1fc4578085110e 0x11c03180450092) (w 0x116456805f00c2 0xe9c23189e30435 0x116022853f112a 0x1f6c398852b0f15)) (q (w 0x20bc3c0877f0f12 0x11e49b8463129a 0x352024c5f10ea9 0x27ec274854513ee) (w 0x328405d891080bf 0x18658f81f50cbe 0x240c48383cd157d 0x1fe439b879f179e)))) (q (q (q (w 0x18e0d480610fea 0x56c32f81331221 0x1e0c39887990fea 0xe5c237878913c2) (w 0x1c5c2bd857f082a 0xccc25f8c551762 0x20608b80aa80ff 0x1fbc24389d91685)) (q (w 0x1860318061017e 0x328448880bb119d 0x6a458f80610672 0x2dcc645832a80c3) (w 0x131c510884280c7 0x1c5c031807f090e 0xf0c02f808100c2 0x17cc00685790912))) (q (q (w 0x15342a481b90b7e 0x26c0e989b117d6 0x190c0248b310156 0xa6c023405f8aae) (w 0x18605683cd0e2a 0x27643cc815b0cda 0x2ac140877f13c2 0x222448840638c86)) (q (w 0x90c5ff835480ff 0x1e2c023801b08ae 0x1fc14d82e70266 0x1e640ad80ad00c2) (w 0x1e244f089850e62 0x174438b82810efe 0x190c055808100c6 0x122434d85128037))))) (q (q (q (q (w 0x6c0bd84df008f 0x1860ec80b88037 0x2c22023c17b008d 0x18e483894d06c6) (w 0xce43fa872b019d 0x2814337407f95ba 0x22f2041cca1102a 0x20c19c807f14be)) (q (w 0x234c10585bf0332 0xefc18580d503a2 0x2ac03e8b1f0352 0x26c598801b0c86) (w 0x17c1e081d3001a 0x19142ab804100c2 0xc8c481407f8092 0x6a4055833914be))) (q (q (w 0x277457d40838102 0x2534499897d010b 0x190c0d480831222 0xf940a040838102) (w 0x32a425784a90142 0x20c2df854b03a2 0x1f4274804700fe 0xf0400680610036)) (q (w 0x10402f83b1077e 0x190c024809b03a6 0x6e2ab8b310c8a 0x25d414d81f3178d) (w 0x210443d8911094a 0x118432f4047808a 0xb041998717008e 0x152c0e88201011e)))) (q (q (q (w 0x5142df85d10b9e 0x114c25240478146 0x19b202fca2108ea 0x18c19c8933010a) (w 0x17c1998b730352 0x131c05180470e2e 0x5e424180f701e6 0xefc1e0800d01a2)) (q (w 0x2041c380230762 0x1a14418848d0d32 0x26c0e985570036 0x190c0248b310156) (w 0x12dc11a401b8616 0x255428b8bc6808f 0x23ec14e8049874e 0x11c5f084630c8e))) (q (q (w 0x190c1a689211306 0x126024893080bf 0x2d14074816114dd 0x24841958abd026e) (w 0x12414d829d121e 0x191c47d8be108c6 0x1a4c498805f0cce 0x1ffa024c6430b52)) (q (w 0x21c25b88470966 0x16a402f86670092 0x12632189310d26 0x233403680d101e1) (w 0xdcc2858231001a 0x18d4231828f06de 0x11c1ef840117c2 0xd344c1835d06be)))))) (q (q (q (q (q (w 0x24c4349864711f6 0x10c32188e50b06 0x177c2d485810576 0xfa40658bd8808f) (w 0x23340f08b271556 0x1544285819504ee 0x23ec5f083ef08c6 0x23942c189310c8e)) (q (w 0x199c20286430576 0x177c2c08693008e 0x11745e1405f8b52 0x17c5bb88470966) (w 0x16040238667080a 0x12434985a90bbe 0x42c1f1805c808f 0x1261178227022a))) (q (q (w 0x7fa02fc69910e5 0x2c942a0406389b6 0xac0188b9280ff 0x33cc3db876b10be) (w 0x1ac43b240318a2e 0x166434d88670346 0x17e347805f10f6 0x1e2040c5571141)) (q (w 0xa6c040884f05ca 0x1234322885710a6 0xbc015802d027a 0xae018886b00be) (w 0x1c443d280ad004d 0x191442982eb03f2 0x213c42f802b1096 0x122412a8866804f)))) (q (q (q (w 0x21cc43d810f00aa 0x184321801b0cae 0x9c32285570616 0x17c015804110be) (w 0x9e43b803110d6 0x27643828aa70609 0x16643ba865b0fde 0xae022802708c6)) (q (w 0x2482016c2710531 0xc3407a402f996a 0x17e02289788063 0x264a03cc0450d85) (w 0x1143634081808a 0x13e022804e8107 0x1ab2042c0450d95 0x1140344087808a))) (q (q (w 0x9c3674069804e 0x11436940bb808a 0x1144ba40cb804e 0x9c35040e9804e) (w 0x43e01386a881eb 0xa08bc0270d49 0x1145d14003804e 0x9c070413d804e)) (q (w 0x50601388b281c3 0x56602280271751 0x56e02280271791 0x7ca0b0c0270fcd) (w 0x9c5ea418b804e 0x72e0138b3c8347 0x10720e9c0450ee1 0x9c5b741f3804e))))) (q (q (q (q (w 0x9c0228a6083eb 0x7e60228b8683ef 0x2b22100c0450e99 0x280a105c027008a) (w 0x9c67d421b804e 0x9c0c4422f808a 0x9c15c4189808a 0x8d6013826c8463)) (q (w 0x10da121c0450d89 0x1144c8425d808a 0x114193426d804e 0x1141d64271804e) (w 0xa6601382a48503 0xa9601380450ea5 0x88a00bc027002d 0x832111c045004e))) (q (q (w 0x10f2106c045004e 0x68215cc027008a 0xcb2013c027008a 0x1145cf41a1808a) (w 0x11602283f68583 0x1e2166c0bb00f1 0x215412e42f381ea 0x1fd44018499092e)) (q (w 0x89402e425d8f1e 0xc1653f8078844b 0xc1e472855b121d 0x196a03ac07512b9) (w 0x1094195430f802a 0x1d602a8074864f 0xcb624083c10a25 0xb6a16bc2d70141)))) (q (q (q (w 0x1d7c065432f81ae 0xd564c18c5a8697 0x249a1b7c9830b4d 0x1fd41c7c78315fe) (w 0x190c4a080ad0cbe 0xe3e056838e872f 0x24f414b869906f1 0xc2c4a0865b0b32)) (q (w 0xe5c199838f0fea 0x2a24337430b8c86 0xc2e18580aa871f 0x24f21cbc6430db1) (w 0x2dfa1cbc3970d32 0x249c321844b091a 0xc2e18588c3072e 0x230c0558025124d))) (q (q (w 0xe5e18588db17be 0x2ac49e8505124d 0xeae4a0830b11b6 0xc2c2a986850bdd) (w 0x4ac00b43ad8d32 0x18241d689390a2e 0xb9451c833f0756 0x1914055829b034a)) (q (w 0x26c482830b11b6 0x5e5f083971282 0x3a21cbc3d910c1 0x191447843ab8b9e) (w 0xb6c09a832a875b 0x73c00b413585f2 0x2d741088426877b 0x267c3dd87f71366)))))))) (q (q (q (q (q (q (q (w 0xc2c46d84d10f46 0xef402a893b127a 0xc2e00b8033075a 0xc2e18586431281) (w 0xbca1a5c34b076d 0x301a179c0a7015e 0x1f821d6c3a713da 0x26dc4af43c98a72)) (q (w 0x3343c2899f0dee 0x44434383c912ae 0x2992066c9651266 0x73c06643c988c6) (w 0xf3613b8432819b 0xf664a684ed157d 0x23f21f1c20b00f1 0xfa632288e7185a))) (q (q (w 0xfa449943ef8e72 0x145c4cd801687d3 0xfde0668957000a 0x31c63689a1002d) (w 0xa6c1fb801b00ae 0xfbc1f480ab015a 0xfa649980cd094a 0x6fe2e881bf1431)) (q (w 0xfa648883e9119d 0x118c4ab87951265 0x2ac0668005002e 0xe41ec43ef9222) (w 0x28c05f80308073 0x1cc40d482bf025e 0x250439a87ad00fa 0x18ec23182290a66)))) (q (q (q (w 0xb9414d80cd12da 0x10c432b4031834a 0xc340d482ad0362 0xfbc1f480cd12da) (w 0x24ca0d8c0ab03ce 0xc340f38043030a 0x33400b89330072 0x2ac01882e512ca)) (q (w 0x24441f481e70086 0xc60d8807d094a 0xc434c85530cad 0xc61f783e9061a) (w 0x1e8c37b873912c9 0x31c00b84630fb6 0x6c14d895f00ae 0xc4473864511fa))) (q (q (w 0x334488893307de 0xc2063c48d0063 0x6c02b41858912 0x25920d8c3ef00af) (w 0x6c400b80b90072 0x3340638041030a 0x30b405540399266 0x244401c88e7119e)) (q (w 0xc6018848d1266 0x113c01cc0570009 0xa1a063c0cd00af 0xb620c2c0310912) (w 0x13541c284810476 0xc417c80050ca2 0xb62063c0c7030a 0x1844b2418585fa))))) (q (q (q (q (w 0x255c0c281b91456 0x11cc3bf89bf1662 0x191447e85ed015a 0x12944b688cf0082) (w 0x31c00b84630062 0x2f7c0184061819a 0x454195403180c2 0x31e199813480c3)) (q (w 0x2a6a018c6430061 0x8dc46c40cd88c6 0x6c62318972830b 0x8a623189731251) (w 0xc2a11bc111126e 0x6c649480050362 0x231449480b910d1 0xc7c48340b98082))) (q (q (w 0x6a402683391662 0x444002807d0136 0x2b431f84630616 0x1e4c01342fd918a) (w 0xc7e1738363149a 0xc7c4838b3110d1 0xd9c61387351002 0x6c4185807d0352)) (q (w 0x2314494809b0452 0x6c617e8949055a 0xb6416d843b14d9 0x1d5434382f90cf6) (w 0x252411b81b085f3 0x8de23180b88363 0xbf60d881110616 0x1be211bc2370361)))) (q (q (q (w 0x48c04b81730dda 0x4e459788dd14aa 0x2e2439381b90e82 0x4cc526812f06c6) (w 0xd9c0d480ad05ce 0x25e15683bd00fa 0x2e446e863b1475 0x1cd404b89071662)) (q (w 0xd9c19c8c270dc6 0xef4002807d0352 0x6c417e809b046e 0x1044628929055a) (w 0x109c33040978156 0x26cc108864511e6 0x1e8c4cf87bb0fee 0x251c4a480550722))) (q (q (w 0x92c04d40b9873e 0x154c483800b128a 0x1a1447988dd17be 0x2e434c86450e72) (w 0x2e4a38097091a 0x6a4088802313ad 0xc2a011c09700fa 0x8e4a480230452)) (q (w 0x2512005c0330015 0x241c2a9829b17ce 0x118c32986850156 0x1a6404b89290616) (w 0x1a12005c00b0046 0x1a6400580050aa6 0x32a005c0970046 0x2b441874023846a)))))) (q (q (q (q (q (w 0x28fc3d0405580aa 0x200c4008783140e 0x2afc413802a812f 0x1fe43c1879f0f42) (w 0xae04d84c90fea 0x24343bf8b6703ed 0x158c0158a3f0f42 0x1324231809700aa)) (q (w 0x1612015c5390136 0x9cc40d81e1032a 0x6c2ef82390c5e 0x154c32d830f0b16) (w 0x26d422040558d32 0x16ac5d581db03c2 0x177c5f582390b02 0x25e34c85530036))) (q (q (w 0xa6205ccaa91205 0x15bc06586f5139a 0x1e3413781f70842 0x25c00a80b916ce) (w 0x2764382849707a2 0x1543fa87ef0f06 0x14e4322802b0c12 0x15c18584c908c6)) (q (w 0x9f2015c00b0136 0x39c01140559552 0x2aa4413892b0a2e 0x2d9c264826f08c6) (w 0x2b12011c00b0136 0x125c32d809787a2 0x154011878f0fea 0x132433685bf08c6)))) (q (q (q (w 0xc3a011c09b0016 0x1fd424b865b012e 0x8c3bf87830e0a 0x1324231866d0b7e) (w 0xd0a011c00b0136 0x1d3c37a8b850536 0x209c49580850a2e 0xfe409382471552)) (q (w 0x196c32f84970932 0x20043c18a070e92 0x132423180231006 0x3a2011c00b0136) (w 0x19c4137849902a2 0x16944ec87050102 0x1e0c58384d30b46 0x2e428b80530efe))) (q (q (w 0x8c40f89031212 0xc2c23184c90056 0x8e005809b00ae 0xae47780ad1181) (w 0x6a403e8a3f0889 0x20043c18a07184e 0x2e3c50040559006 0xc2c2318a3f088a)) (q (w 0x2b7419981a900fa 0x26c32280ab0cbe 0x5442e782a480af 0x1264338866d04de) (w 0xc2c22284630992 0x154164831100fa 0x1e0c04d86450156 0x15c3f787050fea))))) (q (q (q (q (w 0x2b3a04bc00b0046 0x19b419a85cf0282 0x2cc401c82530616 0x1543c9803f14fa) (w 0x1c1404d86590c8a 0x25c0d483390fde 0x1fd43c18a730382 0x2c055802300ae)) (q (w 0xfc01c801680ab 0x6a402a801788c6 0x5a02ac645012e 0x145c0fb40178c8a) (w 0x2c6418585630992 0x29f43ed8b310072 0xa74322809b007e 0x20043f780170156))) (q (q (w 0x8c0058c2715ba 0x5e05580550c12 0x12640a884210549 0x1c14338826f092e) (w 0x197c22987ef13b2 0xb2434c81350666 0x6a403e830b08c6 0x6a403e830b0992)) (q (w 0x8c005809b002e 0x5e17c800b80aa 0x8e00586870f21 0x2c6201fc1cf0015) (w 0xa6c2cc8adf0066 0xc2c231890912a6 0x8c00b800b0222 0x53a00bc0ab007e)))) (q (q (q (w 0x1fbc07d80238e0a 0x2e9c13c830f0662 0x145c44081a90cf2 0x118c58684c70a82) (w 0x2ac00581110616 0x2e0058687002e 0x5e010801d08e9 0x2b02019c1a50f15)) (q (w 0x6144148a3502b6 0x1dfc4d2873b02ae 0x1bcc32088030f46 0x203414d86f50fb6) (w 0x31c0d4403f96d6 0xa1a02acadd0cbe 0xaf41d084890862 0x2c26e809b0e56))) (q (q (w 0x2ac03e81a9000a 0x1a5c2a9823e80af 0x23465e858b002a 0x2c26e809b03d6) (w 0x1f40d480050156 0x1402b87f4800b 0x168c28e82f2800b 0x11d44de839b0b4a)) (q (w 0x5c46082cf17de 0xcfc1364057834a 0xa7c16182330152 0x15c05682eb08ea) (w 0x1cac00b8185034a 0x11d202bc7a70f06 0x1cbc3ed89ef0a52 0x14b45e3407d8e4e))))))) (q (q (q (q (q (q (w 0x2b403e8ac30a56 0x1f603e82be812f 0x86c1e8860b007d 0x1bac03e80a7093a) (w 0x204c45c8079034a 0xe84406829b012e 0x168c06d869700aa 0x196c187858b0b32)) (q (w 0x1fd45b580a515ba 0xc2c23180570f1e 0x2c26e809b000a 0x76446540058156) (w 0x2b4002800b0b32 0x6c463403f8156 0x4a428c85171192 0xe9c01f865b0fea))) (q (q (w 0x118c055802b015a 0xae00280390616 0x145c35a82af17cd 0xfe0ec892f12a6) (w 0xe9c02ac1d9125d 0x2ac005865f007e 0x166401c830b08c6 0x15200dc0150036)) (q (w 0x6c3fa878315fe 0xac3c0800b0b32 0x1600280390616 0x186200dc00b06c2) (w 0xbcc390844903ca 0x1abc28d81a7041a 0xac460380af014e 0x6c3d983a708ea)))) (q (q (q (w 0x1e0c57589d9002e 0x1fd43fb87ef0f4e 0xdc23185990cb6 0x79c01c826b0616) (w 0x2ac32c84dd0136 0x1eca00bc00b000a 0x137404d87e30a0a 0x5c05586590016)) (q (w 0x4fa00dc005006e 0x3466e869b0662 0x3dc5a884db08fe 0x60442d89cf065a) (w 0x1964021848f0d36 0x2c002801b002e 0x1f5a00bc005061a 0x136c4e0401b8302))) (q (q (w 0x6c015c00d08b2 0x1a5c0028251061a 0x16322800b002e 0x27a2005c2971a2d) (w 0x122c10940178b6a 0xde3218c348037 0xe6178845b06d9 0x1c9201fc30916f1)) (q (w 0x116c313405580d2 0x3841fe820080af 0x2c1c27b865b0cbe 0x25e3cd87f51006) (w 0x32002c0050061 0x177c3194031845a 0x2ae159865c8153 0x168c04040b98a62))))) (q (q (q (q (w 0xa5c1808378818f 0x36e2cf82cc8197 0x199c288817f1075 0x103435d40e18d2a) (w 0xf7c4e5807081cf 0x8b41138049001a 0x199c35589968093 0x157200bc69d002e)) (q (w 0x1a740ae836f0c5a 0x18a45ab407188b6 0x1a7400b8071132e 0x14441b9863480e3) (w 0x260c25d845b0b66 0x1602038c69d00e2 0x2dc41b740498092 0x260c5ab41298d3a))) (q (q (w 0x187c34e85b3132e 0x4e6185893e826b 0x45e01e81170d7d 0x4fe344807f1701) (w 0x303a0abc20b12f9 0x1a04380415b86d2 0xb5c08a823a82bb 0x2ee41708b2d01da)) (q (w 0x34c5df8487077e 0x4565f9807881db 0x5c204dc09b12d5 0x132c26941738df6) (w 0x6561d88850830b 0x4220d4c1110271 0x34c44f406780ce 0x70621f8ae28363)))) (q (q (q (w 0x160a0c3c1e9030d 0x144b440498092 0x7662a0867c839f 0x19220edcb530a81) (w 0x126a05ac005016a 0x3ec32f83d10b7a 0x8b41e283330b0a 0x44409c854103b6)) (q (w 0x3e44f800e8223 0x15820edc0050abd 0x144aa41e1800a 0x7de00288cc83d3) (w 0x24c2100c0050921 0x14324420d800a 0x8a6002869e8427 0x243a11ac00512c5))) (q (q (w 0x144ae4237800a 0x8ee002883c8473 0x239211fc0051295 0x141014247800a) (w 0x7e002801e8407 0x95a128c0051909 0x141f34253800a 0x9ae00285fc84af)) (q (w 0x112139c005158d 0x141044045800a 0xbe002802e8413 0x30d213cc005060d) (w 0x20841064005800a 0xb7213ec235047e 0x13aa143c0d305f6 0x4e20ffc1ff0362)))))) (q (q (q (q (q (w 0x12ac09c4299895e 0xabe2538138854b 0x982158c3d10295 0x100c20842618602) (w 0x86010826c857b 0xbca0afc69502bd 0x16c1aa401d803a 0x50e0a187fa84db)) (q (w 0x6fa0dac0590369 0xf9409c41bf86d2 0xb3e1f681388587 0x4e216bc3dd0271) (w 0xfac09c42dd89ca 0xbe6258813885e7 0x4e217dc4b30271 0x135409c42fd896a))) (q (q (w 0xc2626b8138860f 0x4e2185c4d90271 0x12dc09c430d89d2 0xcb61f08138863f) (w 0x4e208cc1190271 0x128409c41138226 0x43608681388663 0x4e219ac4a30271)) (q (w 0x127c09c43438972 0x46e08d813886ab 0x4e21b0cca90271 0x12b409c43678952) (w 0x4e24980128273 0x13ca008c4930021 0x22402443858926 0x7960f282888093)))) (q (q (q (w 0x9a2144c29d1505 0x76203fc67f00fe 0x77c67641d98be2 0x31b20ecc64d03b2) (w 0x31b20efc1d90d12 0x7660ec81df1412 0x7640efc6470c99 0x8e42c6823483b3)) (q (w 0x20a1c8c13f04d3 0x1c0c192439b83ea 0xe8614e81de873f 0xbd418e833306f1) (w 0xb6c06c8182874f 0x47c1bf80591636 0x47e17a82970d26 0x19d44008743074d))) (q (q (w 0x8643498297023e 0xffc36b87b8874f 0x67c1d38247037a 0x7da0dec5190432) (w 0x106c16f84f902de 0x2cec51681b9076e 0x267c4d2879f137a 0x6942dc872d0e5e)) (q (w 0x282c2dc43a788ca 0x19d440187830e56 0x1e41d38247023e 0x740e581a30eba) (w 0x165c2ca8465037a 0xe9e11d823f0a32 0xb7c11982eb03ed 0x2cec2dc81b90042))))) (q (q (q (q (w 0x47c12381a513a6 0x1cc43d189a5037a 0x190412286f3178a 0x7a4323864d074e) (w 0x26c13483a1000a 0x8e428c85970722 0x71436b402184a6 0x6f628c8219033e)) (q (w 0x85c51682710419 0xcdc597831d01fa 0x19340de81a300f2 0x20242cb85950476) (w 0x200c55b8363178a 0x1fac4008a170e86 0x8432382370a32 0xe8404d81e9000a))) (q (q (w 0x8611c82530722 0x1d0c2dc83050649 0x51440188010e56 0x5162df864b0cea) (w 0x9e40dd818f1711 0xe2a0c7c237048e 0x5140c781bd8d26 0x8640cf8b8508c6)) (q (w 0xd8c28c823b0002 0x1e2000c64d046e 0x285c07a831d066e 0x200c40085250e86) (w 0x1cec6008324828b 0x68c37a86410e8a 0x63e040807901d2 0x63c19b89d10b71)))) (q (q (q (w 0x6f41238279034a 0x19d42df85d50bae 0xd8c28c823b028a 0x516000864d046e) (w 0x3f40e480c505a9 0x2fec597813305ca 0x1cac39b8743066e 0x200436f870b00f2)) (q (w 0x119c0e581a31006 0x85c2b48bc50cea 0x191c3268001028a 0x8ec2c5823706c6) (w 0x26c2cb85950a32 0x14b411740018a72 0x1e43c1872b0b72 0x2f1433a81a31006))) (q (q (w 0x14b42dc40c58476 0x2bc3c1872b08ea 0x91c591820c81fb 0x29cc0fb81338812) (w 0x51639789ef0a32 0x165c2ca85190189 0x63e10c85690136 0x5160fb8145019d)) (q (w 0x1cac03c816f0d99 0x51405680cf0346 0x165411f823b03ee 0x91c0d28bdb0b2e) (w 0x63c189831b023e 0x33e000809b0432 0x2f6c0fb80250419 0x47e08f8145848e))))))))) (q (q (q (q (q (q (q (q (w 0x7dc4128a4b0efd 0x4ce28c84630266 0x5be04d85191789 0x1ddc378806714f5) (w 0x16e4192804f010e 0x200439587430f7a 0x31433a819f1006 0x4cc0b7846708ca)) (q (w 0x165428c823b023e 0x33c000809b0b2e 0x34c4fc86d480cf 0x14cc0fb87a305ee) (w 0x95c03c80250346 0x91c0d285b9041a 0x316509823b037a 0xe543d189bd0419))) (q (q (w 0x3140de8247034a 0x165428c858b023e 0x33c03385bf0b2e 0x32000c0010136) (w 0x77a033c30d05ba 0xe441d080210002 0x611c825304d2 0x114040819f0b71)) (q (w 0xa62010c23b01d2 0xc942bb80fb07a2 0xd8c08f8236818b 0x25fc21485b4819f) (w 0xc7c1c1805d07e2 0x3fc1b38299008a 0x48419b825101f6 0x85c10c80e90102)))) (q (q (q (w 0x193418882390476 0x31419b83e281ff 0x1d143df80ff063a 0x31632682390476) (w 0x1bd429284670041 0x8639585190bae 0x3f42dc819f0395 0x29ea07ec72b0102)) (q (w 0x1d1c00187c10eee 0xcdc2dc831d033e 0xe23284670a32 0x29ec084839f0f85) (w 0x13c04387770de2 0x146423384650006 0x3f407482170dea 0x33c062872b0042))) (q (q (w 0x133426586470c9a 0xe8400084c70992 0x165428c823f0476 0x26c13482530b2e) (w 0x10ba000c2390722 0x6f41ac86670bd2 0xcaa001c693069a 0x9412340218232)) (q (w 0x191c326820d0006 0x19a012c58b03ee 0x13e07680d31946 0xa2c63a864b1889) (w 0x1f941e6811900ba 0xc1958343063e 0x13c1a68cd7155a 0x9a42c58647004a))))) (q (q (q (q (w 0x96129800105fe 0x24c08381510ce9 0x200c24b814f0ace 0x1bc423186f50f1e) (w 0x1e3c0a78125010e 0x146411d84710dea 0x26c26485970b2a 0x118c28c86e508c6)) (q (w 0x8e41c88025047e 0x118c4e440258002 0x8da027c23f0992 0x3ac24340878496) (w 0xde41be83bb0306 0x31d414a800d0236 0x464198805d0516 0xcac1a1831f0fca))) (q (q (w 0x191c1a68cd7155a 0x7a402780938d26 0x26c134858b004a 0x417f82390722) (w 0x2d340db402584a6 0xca416c83af06f2 0xc7c264814e809f 0x1dfc124870500ba)) (q (w 0x7dc59f8a7306fa 0x4dc194804f05ee 0xa6c11b8a1501f6 0x191c1a68cd70c9a) (w 0xbfc012863f0d26 0x9a41c8809b0002 0x611f858b04a6 0x19b2011c0230efd)))) (q (q (q (w 0x9631f84c909c6 0xd9a04bc4c9012d 0x101416840c580ce 0x25f2067c29906ce) (w 0x3ae37a88030ad2 0x3ae075813f0135 0x199c4f482950a05 0x55c04d40ed8d3a)) (q (w 0x40c199807901da 0x3ac192831d024e 0x165c2ca823b0b16 0x1bd440186410e06) (w 0xd8c270809a81d7 0x3b423180ea81db 0x1c42f5801881d7 0xcb416b881d0262))) (q (q (w 0xc1c09482af06ce 0xbec333836f06be 0x8e42c5827301d6 0x1a7401782ff046e) (w 0xfea075c00104d2 0xb9c0fb40ed8726 0x3ae075825281fb 0x7dc05686230f15)) (q (w 0x1dfc393837d0302 0x27a414d82950fb6 0x199c13982690c9a 0x162c1a686950c8e) (w 0x73c23182370002 0x335a07fc0eb002a 0x162c129826905f6 0x3ae07f80eb0002)))))) (q (q (q (q (q (w 0x3fe24583070a1d 0x41e22c83090a21 0x42608c830b06cd 0x18d208fc1070019) (w 0xaba092c28f04f6 0x324c1444127886a 0x260c17f845b024a 0x2b434e8333069a)) (q (w 0x1934147826503ee 0x5dc33341258c8e 0x13ac231828f024a 0x94c139869d060e) (w 0x49600080eb0b16 0x22da098c82b04a5 0x2cd42318207024e 0x1040f4806f0832))) (q (q (w 0x2b4325820d03b6 0xdcc0fb80710c72 0x116c0bd818106e2 0x260c09482ff0c9a) (w 0x162c129834d06b6 0x3ac09280010d3a 0x172037c0010262 0xdf2093c2f905fa)) (q (w 0x27a414a806f0d3a 0xb82098c00104a6 0x4c10f81e31976 0xbfc50a8aad0022) (w 0x2b40d2807d053a 0xbd417882470c9a 0x5c325837905c6 0x5ec0c0850903ee)))) (q (q (q (w 0x12f423182950262 0x3ac12982fb13d2 0x1bc09280010d3a 0x4433382528023) (w 0x1bc2c580010d3a 0x461da820c8003 0x4e65f8c0905b5 0x11ba00bc463055d)) (q (w 0x1df2011c1010046 0x4134406f821e 0x1a544f4851480fb 0x4960bc864a81d7) (w 0x792098c2c3055d 0x185c120826300aa 0x4ce26684cb0cd6 0x53e1798309055d))) (q (q (w 0x16020a8c2d7055d 0xd7c01f415785e6 0xa4412c8d16807f 0x6d4206805c82df) (w 0x5de4f4869501d6 0x60434a816f0916 0x16ec20680ea8307 0x2e20b7c69502de)) (q (w 0x16da05cc7a5140e 0x73a0b7c18102de 0x6d611a818f8646 0x6d45a7815d0471) (w 0x8dc326829b0b16 0x8e20dbc1a9041a 0x1a544d98d1700a2 0x184411f827f04be))))) (q (q (q (q (w 0x20143de8aeb151a 0x162c2e88c191002 0x27843ea8c0680a3 0x25cc0e741c98f4a) (w 0x5da0f1c20d046a 0x122c0b781e30b62 0x95c0e4416f8302 0x5de106864d0b16)) (q (w 0x2ec35e82571a31 0x20045468b670b9e 0x1440bb87650fa2 0x113406e858b03ce) (w 0x6dc04d816f047e 0x83411a8279046e 0x1461068235031e 0x1af20b7c1b50419))) (q (q (w 0xf3c1dc803d0eb6 0x173c3d5876b15f6 0x11943d7852f0b92 0x60c11f844d04ae) (w 0x79c028863b02de 0x8d406e858b04f2 0x1460db809b041a 0x14da0b7c4db06c9)) (q (w 0x20043d38a070156 0x3f432640ab9006 0x1a4c01f40fd846e 0x120a01fc297132e) (w 0x14d201ac387006a 0x11bc23b863b056e 0x196c3fa87a70f06 0xfc0e7864d0b16)))) (q (q (q (w 0x95c13c80fd00a2 0x1a5417d866680a3 0x39e07380ea82ef 0x1bd20c7c4eb0479) (w 0x9c08284950316 0x1720a9c15301d2 0x16040d981b58586 0x318c165866e8367)) (q (w 0x199c14889e8836f 0x55a0e4c6951a2e 0xa145b141578be6 0x204160872100ca) (w 0x173c0a040659776 0x78e60c8b670cda 0x8ec06e81e700c9 0x1e7c11a820d047e))) (q (q (w 0x201c5038aeb0dfa 0x3740f18801100a 0x19611f81cf046a 0x29242cf85a10581) (w 0x132c0a085d106d2 0x8ec06e8065099a 0x19611f81cf046a 0x1a439281e516c5)) (q (w 0x276460c820d0996 0x126c1614069846a 0xdec2c08bb107a2 0x1a413585bf00ea) (w 0x1d043828b2f05fe 0x48c3fb87ef15d6 0x12c1a08b6b02d6 0x73c0f3816900ca))))))) (q (q (q (q (q (q (w 0x2daa032c229047e 0x2d9c06d40698ad6 0x281c4ec86fd0cb6 0x1e643cb85d10b9e) (w 0x36e03484fd1446 0x30645b383ab0cd9 0x5062e883aa8247 0x11340e7823b01b5)) (q (w 0x36e11a820d047e 0x7bc17f804919a9 0x16042c182c30422 0x13242df80750cd6) (w 0x345d8806082d7 0x160417982cf0586 0x59a030c62b0112 0x276409941e38232))) (q (q (w 0x1a343fb87ef15d6 0x1684040834116d6 0x8ec0f38b130b3e 0x5ac11a820d089a) (w 0x3f4171806501b6 0x26c11f8279046e 0x81e028864d039e 0x2bac11a82930419)) (q (w 0x81c0748c19100a 0x36c26684cb02d6 0x9e4171823f00ca 0x8dc326805101fa) (w 0x19604d81cf046a 0xcfc0d382570179 0x15205ec1cf0b32 0x306433781e506d6)))) (q (q (q (w 0x197459c87ef13b2 0x19b40f9866e80ab 0x95c05540db9832 0x1541a0808101b6) (w 0x8ec2218449017a 0x1560e78599041a 0xacc3e987a7180d 0x166402a8b590c1e)) (q (w 0x8dc326827903ce 0x26c0e7820d046a 0x122c315818e80ab 0x7340a987f48157) (w 0xce40f5861d1002 0x2ac17f8363184e 0x7a42cc848b02de 0x1d42e485d10b9e))) (q (q (w 0x26c03284f500aa 0xa6c11d805101fa 0x73c11a82370c9a 0x83455481a880ab) (w 0x166404687f50f06 0x193417f81cf046a 0xecc29d406580aa 0xae4559810f0a42)) (q (w 0x40408280810106 0x71c138408d8206 0x2ae559853d0a76 0x2acc0558521021d) (w 0x1a40a38498817b 0x90c26380bb03ea 0x1c1433e871f0e46 0x171c2e28285074a))))) (q (q (q (q (w 0x2f8c3f7819f0b7e 0x28fc58782551516 0x1f442b6823f089a 0x8e413985ff0172) (w 0x193411d827903ce 0x166402a81a9041a 0x442034c1cf046a 0x9542df867d098e)) (q (w 0x73c1068235047e 0x1942cc806903ae 0x1540e7823500a2 0x8dc3ca864c80ab) (w 0x1960d4820d08c6 0x83411b84130c99 0x26dc034c23900fa 0x7a206dc6810352))) (q (q (w 0x19602a80db00ca 0x9fc280879d04f9 0x11341bd837902d2 0xb8c11a820d047e) (w 0x19404d81e90b92 0x3f402880550392 0x4e206dc23504f2 0x3ec046831f0586)) (q (w 0x1d0c5758b2f0482 0x2004402807d156e 0x11345f287fd1006 0x8d42e4823b047e) (w 0x122c075408d87e6 0x314427541018302 0x11540c0848b0a26 0xd3417f808d0202)))) (q (q (q (w 0x36c199898306ba 0x8dc07e827905c6 0x19404d8055041a 0x103c121408d83d2) (w 0x2ae26680aa81b7 0x3094238863b1766 0x40655b87830b92 0x140426680bd02e5)) (q (w 0x1e7c61280af157e 0x1f643c18ab70202 0x2f622685c90fa6 0x6341ce8117079d) (w 0x309455980af01b6 0x1e0c3b38ab70202 0x113405e82411042 0x4cc33740db8b92))) (q (q (w 0x36c3cd8803157e 0x8dc13c81e7017a 0x193411d80fd01ba 0x1a5411f844d0b92) (w 0x83411a81e9011a 0x236032809b00aa 0x18ac2f980210019 0x1861a6802180c2)) (q (w 0x43415787070369 0x340bc80c502c6 0xb0c0be805c817b 0x17d46558cb306ee) (w 0x2f60ab80bd051a 0xb0c20a82bd0051 0x55c1e180bd1306 0x29da014c4f500c2)))))) (q (q (q (q (q (w 0x834030c23900ea 0xa4032809b046a 0x14407e827905c6 0x2e2a014c08d00aa) (w 0x48c1d183990842 0x11bc24b8aa70cda 0x1e5c3c1874913b2 0x118c55f879b0f32)) (q (w 0x67c00440bd8992 0x2f1c1d881cb078e 0x95c0a0818b090e 0x23c0068a7d0192) (w 0xb3c1aa822105fe 0x16fc2c085830b22 0x113414d823b01fa 0x14414881ab02ae))) (q (q (w 0xc7c4c1834300ba 0x83432680bd04f2 0xcd41024009846e 0x11da047c2271936) (w 0x1e9c3c18a33172a 0x25f43fe88031002 0xd140cc85bf04ae 0xa6c028827904da)) (q (w 0x83422682370c9a 0x11dc15a831c818b 0x200c40087830e86 0xbfc004897c8193) (w 0xc7c1a1805d011e 0x14411b820d017a 0x2412b80c88013 0xbfc1b180c50422)))) (q (q (q (w 0x17414d8051011e 0x193405e8343063e 0xa40308237041a 0x1541068237017a) (w 0x19404d8235011a 0x1a540c080fe8013 0x3f402881c91056 0x594079402984f2)) (q (w 0x32cc53a800d00da 0x3ac200845500d2 0xd741af82e30a1e 0x7244158983069a) (w 0x1440c0869504f2 0x3f4014848b01fa 0x2602a8009047e 0x86410a801d08e1))) (q (q (w 0x15d43bf846305fe 0x172014c3d300fa 0x118c57a4055811e 0x1866138b9c80bb) (w 0x2e43d88801036d 0x8e432682370a3e 0x140f480090002 0xd341bc40658136)) (q (w 0xb8c03281cf0d26 0x1960048279052e 0x27644df80ab0fd5 0x1d8442e84670f46) (w 0x193414d823b04ae 0x14000820d046e 0x8e40f4851f0136 0xa8417f823f0012))))) (q (q (q (q (w 0x19400480fd04f2 0x3f4211800880cb 0x102c5d5406984f2 0x18cc15d8549054a) (w 0x7342df80fb098e 0x18419c861d10ca 0xa5c3268693039e 0x1b61b1823f0aaa)) (q (w 0x1b41c5812500d1 0x404d823705fe 0x14400480650542 0x306a034c27901fa) (w 0xd45d580ef00b6 0x155432586330a92 0xe1408d832a806b 0xdd401a842d025a))) (q (q (w 0x192c1c586330bf2 0xa842aa829702f2 0x2cd40ea8072806b 0xa5c096800d06ee) (w 0x2bbc03b405b8aaa 0x15542fc832100b6 0x240328069006a 0xb8c13c80fd00a2)) (q (w 0x34403381e280b7 0x16fc32585eb0f1a 0xc0e7803500b6 0x194150823f00d2) (w 0x3f413c82e30002 0xe04d800900a2 0x2fac3648bab0151 0xa5c2aa82a1006b)))) (q (q (q (w 0x196263826a80b7 0x59c08c84c904d5 0xbfc1bb833300ca 0x1f2c030817901a2) (w 0x11c11f81cf0b7e 0x1bd4559839a80c3 0x200c55b85170b46 0x196264878d0cda)) (q (w 0x1a656689710ea1 0x8740cf81c50db5 0x19438e81f50bb6 0x1bd443280850106) (w 0x14c2032c29b0a2e 0x1e9c03285a5034e 0xb32032c51700d2 0x200c0528b6704de))) (q (q (w 0x1a40c280650fea 0x872032c4c90a2e 0x17c0cf86d50e32 0x11a45b3804501d2) (w 0x176c37a89d908d6 0x2dac13587f50fde 0x2194032804b0682 0x73c14d823b0992)) (q (w 0x7ba025c517030a 0x66c0d982ff06c6 0x3a44de87190ac6 0x1fd43d38121030a) (w 0x1fbc4ec8b670a2e 0x1fbc4ec815b16d6 0x71c1c7405f96d6 0x1602032c3690bb6)))))))) (q (q (q (q (q (q (w 0x95c23b406d859e 0x189408d80a10146 0x1e0c61382ff0112 0x193407e88031002) (w 0x1b40048047039e 0x69c549407380a2 0x3a404080a50b4a 0x17c032807316ce)) (q (w 0x145c0c280690096 0x8ec11b823f00c2 0x26c10682970c9a 0x7a402381cf0ac6) (w 0x144004800300b6 0xa84171827901fa 0x4fc13c800901fa 0x5e421140038012))) (q (q (w 0x1b443e811a8013 0xd1c010404b8226 0x16b40c883808043 0xbe40938357052a) (w 0x99c1c4834a80a3 0xc5c2b981f1099a 0x2d1c28f8c63114e 0x8e404d81e9000a)) (q (w 0xbcc157405b80fa 0x60425d801a80bf 0x8dc55d864c8037 0x57c23182f70606) (w 0x1932030c18105f6 0x18a43238ae5010e 0x174c03086670fbe 0x260c00582470302)))) (q (q (q (w 0x2e348851f0036 0x1d8200dcaad05fd 0x158c03e851f04ae 0x1eec674801680c3) (w 0x268442e87a3060e 0x1f428f806104ae 0x5e10685d30ac6 0x5c0ef863f1535)) (q (w 0x7dc2b1807d0a3e 0xbea005c20d0016 0x1f4106800b0792 0xd4a005c1e90ac6) (w 0x298c236401780c6 0xbec231820d04ae 0x832030c56300fa 0x4643e5406394ca))) (q (q (w 0x166c542404b8096 0xc1c17d82ae80db 0x1de185800c80e7 0xcaa042c3070901) (w 0x21e4cb86650226 0x83400b80cd03ed 0x22618f8130802f 0x20ea046cab50ae9)) (q (w 0x2241b3836f021a 0x42c41d40898616 0x23e1a686670656 0x53a052cb571075) (w 0x260c07040a985f6 0xc1c05482c308be 0x86a055c2fb00e6 0x62053c1a1014e))))) (q (q (q (q (w 0xb3c41680198a8a 0xc1c05483670586 0x2e634a82fb00e6 0x292018c08f0061) (w 0x2ab433382f5005a 0xb634a834d013e 0x3b2047c0a708e5 0xc1c042850d0802)) (q (w 0x21634a82fb00e6 0xcec55689e90061 0x62c29740318d2a 0xc7c3318054814b) (w 0x46400640558686 0x2d4c033805f06ce 0x118c04c405580aa 0x1561a680548133))) (q (q (w 0x294a051c0a304c1 0x1da424383b1145e 0x3e2053c0d3134a 0x316181817d016e) (w 0xa345b2813b03b9 0x57440c86030362 0x1a0433c843b0382 0x2a8c04740c995c6)) (q (w 0x1e944f087571736 0x1d944008396811f 0xa0429740db8e6a 0x23c5fd863b0346) (w 0x36c3d2872904ea 0x95c05e805505fe 0x8fc11a823b041a 0x193411b829b0136)))) (q (q (q (w 0x132402e408f8006 0x2fec0d1811480bb 0x1cac37a8aeb1376 0x200c40281c50f4e) (w 0xbfc1b18be51432 0x8ec28b805d00aa 0x7a42e4829b047e 0x8dc04782350136)) (q (w 0x2852047c64d0006 0xe3401282ff01f6 0x1724264846300ba 0x181a012c517046a) (w 0x30e403384811122 0x83410087af0b16 0x9428b82350b92 0x26c0478b3103d2))) (q (q (w 0x19ba02ec64d047e 0x1cb44028bfb02b2 0x19c2cd859d014e 0x83400787af030a) (w 0x172411d805d01a6 0x15417f8517046a 0x8fc59881e9004a 0x29e04d808f0c9a)) (q (w 0x1b04243803d0329 0x3c39f844d00ce 0x37406982ed041a 0x15417f80a700ba) (w 0x8fc3268517004a 0x7a42e482c903ce 0x8d404d808f1662 0x7dc3bf8824801f)))))) (q (q (w 0xd345ed80550132 0x23c04d864d003e 0x832007c00f047e 0x1d411c823f14ee) (w 0x7e11a809b001e 0xea43ee8aad0051 0x1f6c3b082110f7e 0x1f4231808d0dea)) (w 0x193406482370536 0x8e42e081a90a3e 0x7040f486810e02 0xfc235003e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16175153261),(1,12215287865),(2,128658296529007),(3,99135717566478937183559705),(4,1153054007100694681),(5,9335137995266167136363),(6,13825851550),(7,9372085532107344707764),(8,6912860231),(9,127007418941623),(10,15704498285),(11,69823767941796116151623733),(12,69521425910058092667822232),(13,16979935290),(14,2804202365919269502997),(15,1139542662153928873),(16,8707921675709484277850),(17,3468397758508027043869),(19,115457101678586854822494238),(21,1085491216932651161),(22,76473413586250298140614839),(23,12483739699),(24,1139539913442181307),(25,1387138925356982297),(26,72846488553457669969281200),(27,1139539364021264495),(28,1085491219281666229),(31,1139543212782067865),(32,1245321),(33,1376393),(34,2877989338365145890834),(35,16980517099),(36,1071986469458370715),(37,8892393622245230207066),(38,1080956278068961333),(39,9445786911418738999479),(40,633898146565729628224159653978),(41,68726725337161),(43,1085491219281649833),(45,945895611009718453702929162312),(47,1058467972988395610),(48,139103322218603),(49,7248601170),(50,69825901027375),(51,14966702170),(52,68726054035529),(53,11437661400033671946278),(54,1603343596328165449),(55,1517749360589422596),(56,1139543212849635550),(57,139103322062938),(58,131957099847791),(59,1013432525530710106),(60,1747438439814627332),(62,1917037),(63,17114833137),(64,1769956437951479812),(65,1783467236833591300),(66,1139539363686449242),(67,1139543212782215258),(68,9335110970919288561754),(69,11476992165),(72,1252017190694215701),(73,9335137998564635402330),(74,815246651652620424),(75,126941897095534071412850692),(77,2080894),(78,10403119253),(79,9445872508398961361079),(80,873787398487720084),(81,918833841128570901),(82,14500744182781242916868),(84,1139539913442189402),(85,1139542662892494938),(88,10182836931263069331474),(89,873797844385079445),(90,1135013769598181525),(92,76473413586253047255187546),(93,213860246470686),(97,84626873656075871471214600),(98,972877035851686024),(99,14499703851815465615364),(101,1153054008375943337),(102,3984938122717423902745),(103,70730720777159580685910106),(106,106663500832919),(107,106664910143639),(111,208915598368813),(112,76473229073771915504124092),(113,22817759300),(114,8892344056810403397785),(115,626469599635652632855514022048),(116,215509513912350),(122,1751936541212688388),(131,77380144799410671515336794),(132,1013430874988077146),(134,87421711769690),(135,1787965338231652356),(137,102814874558554),(140,102815008776282),(142,13356212885382383886439),(143,633898146196772202911697715290),(147,123709890592858),(148,76473450484242045321576608),(149,15385025941027131113508),(151,11437553315291949621270),(154,1139543212916842721),(156,120959836307546),(158,51509836377268881955445993092006739986),(159,2089201),(160,1765480880501809182),(161,14832591005),(162,12282298421),(164,11437233557518980227103),(165,1630372891680661578),(166,210015244001311),(167,1058469622255837274),(168,999920077448519770),(170,72846562326919314748604590),(171,1062978720179544154),(172,314460346836157933512206548996),(176,61146779990770796011112817503074746372),(182,3984938117768413618217),(184,1297054836638056472),(186,8389492804),(187,1139540463197847642),(193,9335133495514830807193),(194,4685936919366425239625),(195,56078381670437),(196,37782732221033207562723332),(201,13503521126143666995231),(212,2089050),(214,71335294173754012357468323),(215,72846340749793457857699976),(222,9335137999664952697001),(223,38387563989156953713926185),(228,9335115474516768530585),(229,216059605172228),(231,2064508),(233,1039986903416344969218399502340),(235,17114685665),(236,1148544910854299700),(237,15638249640),(240,16108036264),(244,1884262),(246,8301926641564237709462),(251,1245208),(252,31132902365903947156406276),(253,42540184240299690497366575717697265689),(255,123707340431513),(256,15034163352),(257,1080994767956394169),(260,123160201724054),(261,1751970081485447198),(262,72),(265,2064564),(269,213861655527428),(273,1751961284318208030),(274,1058458074095050908),(277,8781713157804248031390),(280,124835942883488859645296644),(282,1966192),(283,1490998),(284,1917034),(285,5),(287,1835104),(290,1860040527677186101),(291,1376296),(294,8781690601870007148695),(295,15906611387),(299,69),(301,1585336894332592153),(302,8518926508086080325363338781818884),(304,918833841128571028),(313,1917027),(321,13577312605488443400233),(323,100616656699545),(332,122059347935322),(335,1387139475112747028),(336,132506252026009),(337,29621708125842119395303462),(340,1058449279075852442),(343,122060556288090),(344,1630414674062090347),(349,8892402629997193945257),(353,129206375243866),(359,129206240960602),(361,72846599242925462586622112),(366,14966972506),(377,129206509461594),(380,123709890863194),(381,139103322218586),(383,1523770),(387,15101321306),(388,123710025097306),(389,123710024704090),(391,25503285373),(394,101167352111267),(396,12101392913613734617113),(401,8389533769),(403,112162736873626),(407,106664977424546),(420,127558852796623),(424,102816619602077),(427,13691756725),(432,873787398823305306),(435,122060555894874),(438,1085491218946130101),(453,9445818464107210006697),(470,486433844631994388),(485,6815701749346197538292087801585689),(486,100067035119783),(493,8781650092016235233475),(506,14315177857138872139851),(511,1612349146650714147),(516,127005875314841),(524,3800398614489746284564),(552,131407411994782),(566,195720318378057),(616,1603343596931948585),(629,15101321390),(674,100065961246871),(679,127558852739270),(694,2089185),(707,129758144356522),(763,93699720585582987004280887),(764,130857454854339),(768,1603407919570575428),(781,68726658228297),(798,107605761446326966176481300),(805,132507192058014),(806,1474612),(827,8892402629997261234345),(853,8892344075504718577821),(857,1085496718316200105),(878,3252501),(883,3514649),(884,3547417),(889,233103042428978),(891,195720653922377),(895,235302065684530),(896,17181958379),(898,3383643),(900,11437553315291949621286),(920,3547445),(923,3449143),(929,3416379),(933,210015244394575),(939,229254751731762),(944,486442641329258546),(948,3481929),(949,3514697),(951,3187019),(957,4169446090902021226537),(961,3449173),(963,441402794818551833),(975,3514721),(978,3416421),(980,132506722296015),(986,208915598368797),(989,3383659),(990,3416427),(992,3481963),(995,129208120107174),(996,3187055),(997,132507192090782),(1003,1153054008107458720),(1005,227055728476210),(1012,8892344056810604724377),(1016,13356357002219727183975),(1032,13171227499348166475801),(1035,24785488329540690105483284),(1053,139104127639708),(1069,1153053461103444127),(1070,195720318378052),(1080,1612358492768493606),(1084,1085498367852232860),(1096,15436701895),(1105,132506654728361),(1214,1720444884026351671),(1217,16980213949),(1218,3383607),(1227,139104396091548),(1228,132507057873052),(1231,3481957),(1232,486442641933279282),(1238,1630371791967707210),(1241,1630365194897940522),(1244,59380205314121),(1245,1603343596663513133),(1247,3383655),(1248,1085491220154286233),(1260,3383679),(1264,3416405),(1268,139103322218668),(1269,187473981096004),(1271,3514709),(1278,12282405014),(1283,3416445),(1303,1612358493171146822),(1313,229256563671090),(1314,495455339551465542),(1318,93696436745360302324047897),(1319,195735887355940),(1326,70126220762173494508462216),(1330,59380540784713),(1356,210563725279268),(1359,12550840490),(1360,1071983718196240547),(1364,22817759305),(1367,25502916733),(1369,1612349146650828835),(1371,3449191),(1382,25502392397),(1391,563009333626552370),(1397,3481969),(1398,1715930838233284644),(1399,1071984270166532259),(1407,22817611796),(1420,15705358435),(1424,53881573285924),(1432,15503646889),(1447,486447589735604274),(1459,1720444883153903647),(1470,8892393622246505341086),(1484,4058747612061388652585),(1498,13208440772759499759657),(1499,11363460092572981370921),(1507,53881573244978),(1511,11437553315291882373142),(1517,1499289),(1523,56630352355378),(1524,1040440927007817886),(1525,1085496718383702214),(1526,1720568580225638479),(1530,130857387450534),(1531,12101424440460393652249),(1540,113261980008599),(1544,125736254805352517990801458),(1547,1720444884026318895),(1556,94569275646117),(1559,8389484612),(1564,12282355881),(1565,77380144844449417642082479),(1589,8892402629996791333040),(1618,8892393620048757522607),(1621,1071986469458272429),(1647,11544002637),(1654,12282405030),(1664,8389410893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e8c03987bb0fe1 0x9610686f7169e 0x193411a82370536 0x7a400f823900fa) (w 0xbfc14e80248053 0x7a401482f5013e 0x1f434a864d046a 0xac2012c01f0472)) (q (w 0xa63d180730f76 0xa6c10686f71342 0x1f43268235046e 0x15b404d823904e6) (w 0x334014403d803e 0x102410681f70dee 0x26c3268235007a 0x8e403e801f0ada))) (q (q (w 0x11ca012c02504e6 0x95c03683b3003a 0x28bc55989bb041a 0x1bcc3d889ef133e) (w 0xa6c23187570dfe 0x9432682370172 0x7c2b6809b0b92 0xa60f48517046a)) (q (w 0xbec04480a90019 0x2b4106841908c6 0x30e404f81f705fe 0x7a401482f503fe) (w 0x7c01286950c9a 0x86c22480788053 0x4bc0c380c10c26 0xf60d383370e12)))) (q (q (q (w 0x6e40e8806b03d9 0x15603d87c70782 0xf406080a50281 0x15401882ff025e) (w 0x26144cf8aeb149a 0x11cc1d6877f0f0a 0x8ec0fb80ad102e 0xc2318539046a)) (q (w 0xa6c05589a104ae 0x26c3268b31046e 0x94014820d0ada 0x1144073403d803e) (w 0x72442d898306ba 0x1a540c081830916 0x1cc4295863c80ab 0x1e143c487db133e))) (q (q (w 0xf405684730efe 0xa6c12b805503ee 0x2cc42318003046e 0x193401280290156) (w 0xe2a00fc647003e 0x9634985df0b52 0x4a409a866502a9 0x1ea4275800d02f6)) (q (w 0x1842aa82971146 0xa600f80250472 0xbd4204804114b9 0x4a40868996807b) (w 0x1560bd82fb06ce 0xefc1048545019d 0x1554451854f00ce 0xa6c10081f70f0e))))) (q (q (q (q (w 0xa5c2aa803d046e 0x192a01ec01f004a 0xf401f81bd0012 0x94349864d04e6) (w 0xdfa004c01f0052 0x11c00f402582f6 0x2e00582388053 0xf6004801f0052)) (q (w 0xf401fc56d0135 0x1eac4f78afe807b 0x8e40fb885d015a 0x193410682570002) (w 0x19d202ec01f0052 0x1f6c0fc84cd06d6 0x6e414382370536 0x1e8c4ec89bf10e2))) (q (q (w 0x95c522885d076a 0x8fc0f4823b041a 0xf432680010472 0x17401b801f1632) (w 0x4fc04d80090052 0x152000c647003e 0x21c0bb40098616 0x40a2401f869a)) (q (w 0x265a014c6470c9a 0xd34049832b0226 0xdc4dc820c806f 0x58201bc27300fa) (w 0x1cc4141829f015e 0x1eb43e884cb008a 0x2d9c336846708ca 0x1dec2688a990256)))) (q (q (q (w 0x8ec11a8075037e 0x91c0d2829b047e 0x26c11c827300fa 0x13340a484f8807b) (w 0x1b7c1068091088e 0xafc0dd81cb003a 0x1c240978033176e 0x1eb439a87990e62)) (q (w 0xa6c11d85310256 0xbfc0b68465034a 0x1f4139803d006e 0x8fc00082470006) (w 0x26c3268029046e 0xc023800e8007 0x1f4139816c8007 0xa411b8001048e))) (q (q (w 0x1a0423187010c9a 0x2e62001c0030352 0x191c001400f8b92 0x340bd837a8007) (w 0x1c41478076803b 0x265c0bf810706fa 0xbec34a8177026a 0x5e03e80168053)) (q (w 0x2c00b816d046d 0x1f400082470006 0x193403f809b08c6 0x11b440881f6802f) (w 0x1f4042820d0916 0x412381a50472 0xc00f82ff053a 0x116c652811e803f)))))) (q (q (q (q (q (w 0x7dc4c186650302 0x2c00f82eb0052 0x6a417d80090136 0x91c3268273002e) (w 0x11c00186950002 0x1e8c122801a8013 0x2e000824709a2 0x844005846300e5)) (q (w 0x1d40a589b307a2 0x13443d187bb0006 0x8d400082470472 0x19340018273007e) (w 0x17d4655400b8012 0x1934000804c802f 0xc00581d70136 0x10ac070401b8012))) (q (q (w 0xdec0f082030692 0x199c41d817f0002 0xc42f98695069a 0x8dc14d800f03d2) (w 0x41238235005a 0x60eb809b0c9a 0x27a433182270b0d 0x6c17f80310002)) (q (w 0xc005800908c6 0x2c00480030156 0xe10980018c8e 0x12a004c3070905) (w 0x32005c1131332 0x30ec275400f851e 0x177c33b401b8d3a 0x7e2aa858b002a)))) (q (q (q (w 0xa62c580350029 0x19c2016c2cf0b11 0x26144ec83630bee 0x18c422c800e8063) (w 0x3e34e87cb0c5e 0x31a019c00b0655 0x426240358b4a 0xf600081ce806f)) (q (w 0xa2000c0010169 0xaea014c2970aaa 0x305c05d403f9332 0x101401b40458416) (w 0x46414c83670286 0x228c03387a9001a 0x3645be80d6806f 0xabc44882cf090e))) (q (q (w 0xb6a023c307029e 0x53c006404b81b2 0x534061404d8212 0x176156800280ab) (w 0x18d2023c051008d 0x942c580150f96 0xc01c869d05e2 0xc1788046802b)) (q (w 0x122c028850e804b 0xc1c34e81810606 0x1bc1e540478006 0x25a003c19d000e) (w 0x2741b3406180ba 0xbc402c836c80d7 0x122c07b40598006 0x1b600181810606))))) (q (q (q (q (w 0xc17881570025 0xa64000803e80df 0x2fa406a83610142 0x2bbc5f585f900ce) (w 0x62ef85551146 0xb1c05980b70449 0xfe00183570606 0x27f2033c9fd0005)) (q (w 0x21e2038c0031812 0xa6402f8073826e 0xaba02fc2dd05e6 0x53a039c29900e6) (w 0x1d6001869d00a2 0x544001806b04c1 0x28c57f406b80b2 0x2f6c02c806b05f2))) (q (q (w 0xc61c807109d6 0x1de184807680d7 0x49c1ab829501c9 0x1f5c03b851105f2) (w 0xc01c869d0302 0x35c1ed836c8073 0xf0426d8aa100ce 0x19e00180130bd2)) (q (w 0xce00183470065 0xc9a03bc307055d 0xc00581390586 0xb14001407b824e) (w 0x216181800280ff 0xa043c3010005 0xd3c0014089868e 0x23e02e80b0811b)))) (q (q (q (w 0xbba048c2c70005 0x2dc001409380ba 0x2661788002812f 0xa04ec3510005) (w 0x254001409f86ae 0x2860d78002812b 0xa051c0b30005 0x2a7c00140a5835a)) (q (w 0x2a602e825c814f 0xa055cced0005 0x32c001405780ae 0x17602e81d8815b) (w 0xa028c0510005 0x31400140218042 0x2be11680a68007 0xcaa033c09900cd))) (q (q (w 0x1ea024c0890092 0x132005c00b0552 0x860578021049e 0x2a01bc555006d) (w 0x17a005c07b011a 0xb4197404d8bc6 0x1794055831504ee 0xb604c804d00e2)) (q (w 0x1f044ec861b00b5 0x1fd43fb87ef156e 0x8fc0168239061e 0x1e2016c03d03d2) (w 0xf411d87b501be 0x16e01e8acd009b 0x1e7c23b825b011d 0x2d9c40188070f06))))))) (q (q (q (q (q (q (w 0x20404180e90dba 0x1942d28467067a 0x6140348be70312 0x145c106825700a6) (w 0xbc01e823b06c6 0x26c17f802d046e 0xca2016c23f03d2 0xc3c3fb87c1023a)) (q (w 0x7a411c807d000a 0xb40448033007a 0x2664012402d8136 0x1aa012c0590d3a) (w 0x145c106825713d6 0x2fdc11883f480a7 0x1eec3b583ff135a 0xecc3d187ab137e))) (q (q (w 0x95c522846d0022 0x7dc27a8517041a 0x14c123803d0476 0x9411c807d000a) (w 0x26c30480990072 0x4617f802d03d2 0x1d41b382cf0031 0x144150830700ee)) (q (w 0x44016869d010e 0xf543558cde8033 0x43c04a8773024e 0x21c455985730372) (w 0x119c3d189bf0f76 0x1d8430083b50766 0x95c0208a4500ae 0x145c1508307041a)))) (q (q (q (w 0xbc11b802d03d2 0x1403e82390022 0xf411d809b0032 0x83412b81fa8033) (w 0x9634e804703ee 0x1ec43d2846d0419 0x9411c807d176a 0x8dc00c824703d2)) (q (w 0xb404d82ff0022 0x1a7404c804e8023 0x2b200cc00b0112 0x29a012c0890d3a) (w 0x1ec43de85750422 0x8dc0128247176a 0x8e403e80050032 0x26c01680110016))) (q (q (w 0x182002c1e90a2e 0xf411d8aa90f06 0x26c005c23f041a 0x540314011800a) (w 0x83200ac03d052e 0x54017801997ce 0x1400881e908c6 0x1e3b48006802b)) (q (w 0x299415587850b46 0x7dc00c8b2101c6 0x18245ed820d04ae 0x91c23184f50a2e) (w 0xb601e823b03d2 0x7dc05f804300d9 0xa8c39a82e9179e 0xbc1b181c30eae))))) (q (q (q (q (w 0x145c04d802d046e 0x118c17f801103d2 0x5600a8247000a 0x2740258999001d) (w 0x116400e400f8132 0x2bc34e80851382 0x1e1200dc0890036 0x38c2d182a7000e)) (q (w 0x7dc03180191642 0x182400782370036 0x7a412384f50a2e 0x76c12b820d08c6) (w 0x18a003c03d0476 0x54012800700fa 0x1423181e90022 0x281c5578380800b))) (q (q (w 0x2f3c0158735051e 0x60403680bf01a2 0x1e01e869d010a 0x5d2002c13f0009) (w 0x30bc11c806f0b16 0x3e01e800504ae 0x119c39e80930279 0x2b7c5b38bed0416)) (q (w 0x27643cf836312fa 0x1fe417f802f0e6e 0x9cc01b87f50fde 0xa4000865b0472) (w 0x8dc04d800503ce 0xf411f81a9001e 0x25c61480908023 0xb0c4cc85ad013e)))) (q (q (q (w 0x3c1e685890b06 0x5600285df010a 0x21e40cb82c3007d 0x177c04b807f0146) (w 0x22c01f4019800a 0x266443c85830586 0x3c200dc0050bbe 0x6c001817d08fa)) (q (w 0x542a88bf50032 0x10c61782390bbe 0x37412b80050022 0x2bb2001c03d010a) (w 0x83c32d82730332 0x21c14b80290002 0x10412b80050aaa 0x3d2000c03d0006))) (q (q (w 0x16c2328467033a 0x1dfc3f78a43149e 0xd8c0188c110f46 0x8e401982ff005e) (w 0x412382e9185e 0x6a400782370136 0x8040fb820d04ae 0x601e823b0006)) (q (w 0x49c04f82950fd1 0x122c4e0850f08b6 0xc1c34e80850302 0x192c0bd82d28007) (w 0x28431c8637024e 0x1554043829700ae 0xc02083070d3a 0x99c3844011800a)))))) (q (q (q (q (w 0x1ba41928055004e 0x1db43a189d9130a 0xec418c87650ec6 0xba407d8545090e) (w 0xd8c01781f70076 0x6a404d823705fe 0x141c06a8008802b 0x5c0528c6b001a)) (q (w 0xd9c09382950b5a 0xb3c161809f002a 0x177c010807305e6 0xc106830709ea) (w 0x260088247000a 0xf2c3a580450ef1 0x1b9c3b5805517ee 0x34043d187ab13b2))) (q (q (w 0x8e403e827308da 0x6a404d86090012 0x8dc174825709ea 0x44123803b001e) (w 0x4106800303ee 0xe2418c4001807a 0x1be40c983d702e2 0x1f24339849709f6)) (q (w 0x1e6401a81590ede 0x74c4ec87050ed2 0x1e144f087830046 0xbfc55484c90efe) (w 0x4c024823f082e 0x118c29c860900ce 0x164c2c580990002 0x26c2ef85a30b4a)))) (q (q (q (w 0x834359824700ba 0x8ec002807d04ae 0x95c0714003807a 0x196c3fa87830002) (w 0xe01e80030013 0x4fc04d800b0001 0x1f1c115824c8017 0x1b400380d10372)) (q (w 0x4fc04d8003046e 0x162c02482ff0086 0x14005801f0bbe 0x132003c03d00fa) (w 0x7f4526897d0446 0x1cd440087f50152 0x290c3c1852b0e22 0xba401d80e3178e))) (q (q (w 0xbfc017800703ee 0x8dc00084630092 0xc09f809b0b46 0x83400f824704ae) (w 0x1f42ef858b0016 0x2411d803d000a 0x832000c235007a 0x803d0646)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2466541 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,Z983,(R u70 Z1935 70),Z2854⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3978,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1170,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u96 Z3294 96)⟩,⟨⟨Z590,Z4063,Z590,Z590⟩,(R u96 Z1412 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3481⟩,⟨(R u96 Z784 96),(R u96 Z1639 96),(R (R Z2747 u113 113) u125 125),Z3708⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3910,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1034,(R u7 Z1974 7),Z2890⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4003,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1226 57),Z2306,Z3317⟩,⟨⟨Z633,(R Z4087 u60 60),Z633,Z633⟩,(R Z1452 u61 61),(R u57 Z2502 57),Z3546⟩,⟨Z856,(R u50 (R u42 Z1701 42) 50),Z2768,Z3763⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3935,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1073 6),Z2016,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z477,(R Z4020 u100 100),Z477,Z477⟩,(R Z1294 u58 58),(R Z2378 u106 106),Z3357⟩,⟨⟨(R u70 Z677 70),Z4138,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,(R (R Z2619 u52 52) u59 59),Z3589⟩,⟨Z905,(R u107 Z1789 107),Z2807,Z3806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3956 u100 100),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R Z2062 u100 100),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z549 u44 44),Z4043,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),Z2416,Z3425⟩,⟨⟨(R u71 Z723 71),Z4161,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,(R (R Z2699 u100 100) u114 114),Z3651⟩,⟨Z945,Z1883,Z2834,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,(R u70 Z1944 70),Z2859⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3982,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1189 u32 32),(R u107 Z2255 107),(R u96 Z3299 96)⟩,⟨⟨(R Z602 u5 5),Z4071,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1418 96),Z2476,Z3498⟩,⟨(R u1 Z798 1),(R u1 Z1653 1),(R (R Z2752 u113 113) u125 125),Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3916 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,(R u71 Z1988 71),Z2901⟩,⟨⟨Z433,Z4007,Z433,Z433⟩,(R u57 Z1234 57),(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨(R u6 Z644 6),(R Z4105 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R Z1476 u89 89) u95 95) u125 125),(R u50 Z2547 50),Z3564⟩,⟨Z866,(R u50 (R u42 Z1710 42) 50),Z2781,Z3780⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3939,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1086 70),Z2023,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨Z501,Z4027,Z501,Z501⟩,Z1322,Z2385,Z3376⟩,⟨⟨(R u7 Z691 7),Z4143,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1509 96),(R (R Z2641 u113 113) u123 123),Z3596⟩,⟨Z921,(R Z1822 u52 52),Z2811,Z3818⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3964,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),(R u57 Z2081 57),Z3211⟩,⟨⟨(R Z553 u44 44),Z4047,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1383,(R u107 Z2421 107),Z3439⟩,⟨⟨Z739,(R Z4165 u60 60),Z739,Z739⟩,Z1552,Z2704,Z3656⟩,⟨Z952,Z1890,Z2838,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3986,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u96 Z1200 96),(R (R Z2275 u100 100) u106 106),Z3304⟩,⟨⟨Z613,Z4075,Z613,Z613⟩,Z1428,Z2485,Z3509⟩,⟨(R u65 Z821 65),(R u65 Z1673 65),Z2757,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R u71 Z1997 71),Z2907⟩,⟨⟨Z442,Z4011,Z442,Z442⟩,Z1277,Z2357,Z3331⟩,⟨⟨(R u70 Z661 70),(R (R Z4110 u60 60) u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R Z1480 u89 89) u95 95) u125 125),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3570⟩,⟨(R Z894 u114 114),Z1746,Z2788,Z3786⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3946,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1097 70),Z2034,(R u122 Z3092 122)⟩,⟨⟨(R u107 Z507 107),Z4031,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1345 u59 59),Z2398,Z3384⟩,⟨⟨(R u7 Z700 7),Z4153,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1513,(R (R Z2646 u113 113) u123 123),Z3606⟩,⟨Z928,Z1852,Z2815,Z3827⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3970,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z574,Z4054,Z574,Z574⟩,(R u96 Z1402 96),(R u107 Z2427 107),Z3446⟩,⟨(R Z760 u32 32),(R u96 Z1625 96),Z2713,Z3663⟩,⟨Z965,(R Z1901 u69 69),Z2843,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,Z1022,(R u7 Z1962 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z391,Z3997,Z391,Z391⟩,Z1212,(R (R Z2299 u46 46) u61 61),(R u96 Z3308 96)⟩,⟨⟨Z622,Z4082,Z622,Z622⟩,Z1440,(R u57 (R u50 Z2493 50) 57),Z3519⟩,⟨Z845,(R u42 Z1695 42),(R u50 Z2764 50),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),(R u71 Z2003 71),Z2911⟩,⟨⟨(R Z469 u106 106),Z4015,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1286,Z2365,Z3339⟩,⟨⟨(R u70 Z670 70),Z4134,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2594,Z3577⟩,⟨Z898,(R Z1772 u43 43),(R Z2801 u114 114),Z3792⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3950,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),Z2045,Z3158⟩,⟨⟨(R u107 Z519 107),(R Z4036 u100 100),(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),Z2412,Z3390⟩,⟨⟨(R u7 Z706 7),Z4157,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1519 96),Z2691,Z3623⟩,⟨Z935,(R Z1876 u5 5),Z2823,Z3831⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3974 u60 60),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u107 Z2201 107),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,(R u96 Z1408 96),(R (R Z2457 u44 44) u46 46),Z3470⟩,⟨(R u96 Z771 96),(R u96 (R Z1635 u95 95) 96),Z2729,Z3689⟩,⟨(R Z975 u52 52),(R u6 Z1915 6),Z2847,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z986,(R u70 Z1938 70),Z2855⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3979,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1176,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3295⟩,⟨⟨Z596,(R Z4065 u100 100),Z596,Z596⟩,(R u96 Z1413 96),Z2465,Z3483⟩,⟨Z787,Z1640,(R (R Z2748 u113 113) u125 125),Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3911,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,(R u7 Z1976 7),Z2891⟩,⟨⟨Z421,Z4004,Z421,Z421⟩,(R u57 Z1229 57),Z2311,Z3318⟩,⟨⟨(R u6 Z635 6),Z4088,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1453 u61 61),(R u57 Z2503 57),Z3547⟩,⟨(R u50 Z858 50),(R u42 Z1704 42),(R u50 Z2770 50),Z3775⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3936,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1074 6),Z2017,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z480,Z4023,Z480,Z480⟩,(R Z1295 u58 58),(R Z2380 u106 106),Z3372⟩,⟨⟨(R u70 Z679 70),Z4139,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1502 u32 32),Z2626,Z3591⟩,⟨Z907,(R Z1795 u100 100),Z2808,Z3809⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3961,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R u57 (R u42 Z2070 42) 57),(R u122 Z3201 122)⟩,⟨⟨(R Z550 u44 44),Z4044,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1375,Z2418,Z3433⟩,⟨⟨(R u71 Z727 71),(R Z4162 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2700,Z3652⟩,⟨Z947,Z1884,Z2835,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u70 Z1946 70),Z2863⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3983,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1191 96),(R u107 Z2256 107),(R u96 Z3300 96)⟩,⟨⟨Z609,Z4072,Z609,Z609⟩,(R u96 Z1419 96),Z2479,Z3500⟩,⟨(R u1 Z802 1),(R u1 Z1659 1),Z2753,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,(R u71 Z1991 71),Z2903⟩,⟨⟨(R u42 Z434 42),Z4008,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u57 Z1235 57),(R Z2326 u125 125),Z3323⟩,⟨⟨(R u6 Z647 6),(R Z4107 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R Z1477 u89 89) u95 95) u125 125),(R u50 Z2548 50),Z3566⟩,⟨Z872,(R (R (R Z1743 u100 100) u106 106) u114 114),Z2782,Z3782⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3943,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1089 70),Z2025,(R u122 Z3089 122)⟩,⟨⟨Z503,Z4028,Z503,Z503⟩,Z1327,Z2390,Z3378⟩,⟨⟨(R u7 Z694 7),(R Z4144 u60 60),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1510 96),(R (R Z2642 u113 113) u123 123),Z3598⟩,⟨Z924,(R (R Z1823 u44 44) u52 52),Z2812,Z3823⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3967,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R u57 Z2083 57),Z3231⟩,⟨⟨Z559,Z4048,Z559,Z559⟩,Z1389,Z2422,Z3441⟩,⟨⟨Z743,(R Z4166 u60 60),Z743,Z743⟩,Z1553,Z2706,Z3658⟩,⟨Z953,Z1892,Z2839,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1009,(R u70 Z1951 70),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z373 1),Z3987,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1202,Z2276,(R u96 Z3305 96)⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,Z1430,Z2486,Z3510⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R u50 Z2758 50),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3928,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),(R u71 Z1999 71),Z2908⟩,⟨⟨Z450,Z4012,Z450,Z450⟩,Z1280,Z2358,Z3333⟩,⟨⟨(R u70 Z664 70),(R Z4111 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3572⟩,⟨(R Z895 u114 114),Z1749,Z2793,Z3787⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3947,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),Z2035,(R u122 Z3093 122)⟩,⟨⟨(R u107 Z510 107),Z4032,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1346 u59 59),(R Z2404 u43 43),Z3385⟩,⟨⟨(R u7 Z701 7),Z4154,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2678,Z3610⟩,⟨Z929,Z1869,Z2817,Z3828⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3971,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,Z1403,Z2432,Z3454⟩,⟨(R Z763 u32 32),(R u96 Z1627 96),(R Z2721 u61 61),Z3665⟩,⟨Z972,Z1905,Z2844,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3907,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),(R u7 Z1965 7),Z2887⟩,⟨⟨(R u65 Z396 65),Z3998,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1220 57),(R (R Z2300 u46 46) u61 61),(R u96 Z3309 96)⟩,⟨⟨Z625,Z4084,Z625,Z625⟩,Z1442,(R u57 (R u50 Z2496 50) 57),Z3522⟩,⟨Z847,(R u50 Z1696 50),(R u50 Z2765 50),Z3760⟩⟩,⟨⟨⟨Z161,Z3932,Z161,Z161⟩,(R u6 Z1067 6),(R u71 Z2004 71),(R u57 Z2926 57)⟩,⟨⟨(R Z472 u106 106),Z4016,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1291 u58 58),Z2369,Z3341⟩,⟨⟨(R u70 Z673 70),Z4135,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,(R (R Z2615 u52 52) u59 59),Z3579⟩,⟨Z900,(R u107 Z1783 107),(R Z2802 u114 114),Z3801⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3951,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,Z2051,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z521,Z4039,Z521,Z521⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),(R u107 Z2413 107),Z3410⟩,⟨⟨(R u71 Z714 71),Z4158,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1520 96),(R (R Z2694 u100 100) u114 114),Z3642⟩,⟨Z937,Z1879,Z2824,Z3833⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3975,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u107 Z2203 107),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨Z580,(R Z4060 u60 60),Z580,Z580⟩,Z1409,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3471⟩,⟨(R u96 Z775 96),(R u96 (R Z1636 u95 95) 96),Z2730,Z3690⟩,⟨(R Z976 u52 52),(R u6 Z1918 6),Z2849,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u70 Z1940 70),Z2856⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3980,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1184 u32 32),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3296⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,(R u96 Z1414 96),Z2470,Z3486⟩,⟨Z792,(R u1 Z1644 1),(R Z2750 u125 125),Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3912,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,(R u7 Z1977 7),Z2896⟩,⟨⟨(R u42 Z425 42),Z4005,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u57 Z1231 57),Z2317,Z3319⟩,⟨⟨(R u6 Z638 6),Z4089,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1454 u61 61),(R u57 Z2505 57),Z3550⟩,⟨(R u50 Z860 50),(R u50 Z1705 50),(R u50 Z2771 50),Z3776⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3937,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1076 6),Z2019,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z496 u43 43),Z4024,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u122 Z1315 122),(R Z2381 u106 106),Z3373⟩,⟨⟨Z686,Z4141,Z686,Z686⟩,(R Z1505 u32 32),Z2627,Z3593⟩,⟨Z913,Z1800,Z2809,Z3810⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3962,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R u57 (R u42 Z2072 42) 57),(R u122 Z3202 122)⟩,⟨⟨(R Z551 u44 44),(R Z4045 u60 60),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1377,(R u107 Z2419 107),Z3434⟩,⟨⟨(R u71 Z730 71),Z4163,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2701,Z3653⟩,⟨Z948,Z1886,Z2836,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,(R u70 Z1947 70),Z2869⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3984,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1194 96),(R u107 Z2259 107),Z3301⟩,⟨⟨Z610,Z4073,Z610,Z610⟩,(R u96 Z1420 96),Z2482,Z3505⟩,⟨(R u1 Z811 1),Z1661,(R u50 Z2754 50),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3923,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,(R u71 Z1993 71),Z2904⟩,⟨⟨(R u42 Z437 42),(R Z4009 u60 60),(R u42 Z437 42),(R u42 Z437 42)⟩,Z1269,(R (R Z2327 u105 105) u125 125),Z3327⟩,⟨⟨(R u6 Z650 6),(R Z4108 u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1478 u95 95) u125 125),(R u50 Z2560 50),Z3568⟩,⟨Z876,(R (R Z1744 u106 106) u114 114),Z2783,Z3783⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3944,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1091 70),Z2028,(R u122 Z3090 122)⟩,⟨⟨(R u107 Z504 107),(R Z4029 u60 60),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1328,Z2392,Z3380⟩,⟨⟨(R u7 Z695 7),Z4145,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1511 96),(R (R Z2644 u113 113) u123 123),Z3602⟩,⟨Z925,(R (R Z1824 u44 44) u52 52),Z2813,Z3824⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3968,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),(R u42 Z2126 42),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z569,Z4049,Z569,Z569⟩,(R (R Z1400 u32 32) u60 60),Z2424,Z3443⟩,⟨⟨Z746,Z4167,Z746,Z746⟩,(R Z1555 u32 32),Z2707,Z3660⟩,⟨Z956,Z1895,Z2840,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3904,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1013,Z1952,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z377 1),(R Z3991 u100 100),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 Z1204 96),Z2289,(R u96 Z3306 96)⟩,⟨⟨Z618,(R Z4078 u100 100),Z618,Z618⟩,Z1431,Z2487,Z3512⟩,⟨(R u65 Z830 65),(R (R Z1687 u105 105) u113 113),(R u50 Z2759 50),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3929,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,(R u71 Z2000 71),Z2909⟩,⟨⟨Z453,Z4013,Z453,Z453⟩,Z1281,Z2359,Z3335⟩,⟨⟨(R u70 Z667 70),(R Z4112 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,(R (R u50 Z2566 50) u58 58),Z3574⟩,⟨(R Z896 u114 114),Z1752,Z2794,Z3789⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3948,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),Z2039,(R u122 Z3094 122)⟩,⟨⟨(R u107 Z513 107),Z4033,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1348 u59 59),(R u107 Z2409 107),Z3386⟩,⟨⟨(R u7 Z703 7),(R Z4155 u60 60),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2680,Z3613⟩,⟨Z931,(R Z1874 u5 5),Z2820,Z3829⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3972,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),(R (R (R u42 Z2142 42) u46 46) u58 58),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z577,Z4057,Z577,Z577⟩,(R u96 Z1406 96),Z2435,Z3458⟩,⟨(R u96 Z768 96),(R u96 Z1629 96),(R Z2722 u61 61),Z3666⟩,⟨(R Z973 u52 52),(R u6 Z1909 6),Z2845,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3908,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1028 u5 5),(R u7 Z1967 7),Z2888⟩,⟨⟨(R u65 Z399 65),Z3999,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),(R (R Z2301 u46 46) u61 61),(R u96 Z3310 96)⟩,⟨⟨(R Z627 u69 69),Z4085,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),(R u57 (R u50 Z2497 50) 57),Z3524⟩,⟨(R u50 Z849 50),(R u42 Z1698 42),(R u50 Z2766 50),Z3761⟩⟩,⟨⟨⟨Z162,(R Z3933 u60 60),Z162,Z162⟩,(R u6 Z1069 6),Z2005,(R u57 Z2927 57)⟩,⟨⟨(R Z473 u106 106),Z4017,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1292 u58 58),Z2371,Z3351⟩,⟨⟨(R u70 Z674 70),Z4136,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,(R (R Z2616 u52 52) u59 59),Z3581⟩,⟨Z902,Z1784,(R Z2805 u114 114),Z3803⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3952,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,(R Z2059 u100 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z527,Z4040,Z527,Z527⟩,(R (R Z1372 u89 89) u123 123),(R u107 Z2414 107),Z3415⟩,⟨⟨(R u71 Z717 71),(R Z4159 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1522 96),(R (R Z2696 u100 100) u114 114),Z3644⟩,⟨Z939,Z1880,Z2829,Z3835⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3976,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1158 u95 95),(R u107 Z2205 107),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨Z583,Z4061,Z583,Z583⟩,Z1410,(R (R Z2459 u46 46) u64 64),Z3472⟩,⟨(R u96 Z777 96),(R u96 (R Z1637 u95 95) 96),Z2736,Z3691⟩,⟨(R Z977 u52 52),(R u6 Z1921 6),Z2850,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R u70 Z1941 70),Z2857⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3981,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1187 u32 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u96 Z3297 96)⟩,⟨⟨(R Z601 u5 5),Z4069,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1416,Z2472,Z3488⟩,⟨(R u1 Z795 1),(R u1 Z1650 1),(R (R Z2751 u113 113) u125 125),Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3915 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,(R u7 Z1978 7),Z2897⟩,⟨⟨(R u42 Z431 42),Z4006,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 Z1232 57),(R (R Z2323 u105 105) u125 125),Z3320⟩,⟨⟨(R u6 Z641 6),(R Z4104 u100 100),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,(R u57 Z2506 57),Z3563⟩,⟨(R u50 Z863 50),(R u50 (R u42 Z1707 42) 50),Z2777,Z3778⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3938,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1077 6),Z2022,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z500 u43 43),Z4026,(R Z500 u43 43),(R Z500 u43 43)⟩,(R Z1316 u89 89),Z2382,Z3375⟩,⟨⟨(R u7 Z688 7),Z4142,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1508 96),Z2639,Z3594⟩,⟨Z916,(R (R Z1820 u44 44) u52 52),Z2810,Z3817⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3963,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),(R u57 (R u42 Z2074 42) 57),(R Z3208 u125 125)⟩,⟨⟨(R Z552 u44 44),Z4046,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1378,(R u107 Z2420 107),Z3437⟩,⟨⟨(R Z735 u95 95),Z4164,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1550,Z2703,Z3654⟩,⟨Z951,Z1889,Z2837,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,(R u70 Z1949 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z368,Z3985,Z368,Z368⟩,(R u96 Z1198 96),Z2268,(R u96 Z3303 96)⟩,⟨⟨Z612,(R Z4074 u60 60),Z612,Z612⟩,Z1421,Z2484,Z3508⟩,⟨Z814,(R u65 Z1670 65),Z2755,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3924,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R u71 Z1994 71),Z2906⟩,⟨⟨(R u42 Z440 42),(R Z4010 u60 60),(R u42 Z440 42),(R u42 Z440 42)⟩,Z1274,(R (R Z2328 u105 105) u125 125),Z3328⟩,⟨⟨(R Z656 u46 46),(R Z4109 u100 100),(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3569⟩,⟨Z882,(R (R (R Z1745 u100 100) u106 106) u114 114),Z2787,Z3784⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3945,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1093 70),Z2033,(R u122 Z3091 122)⟩,⟨⟨Z506,Z4030,Z506,Z506⟩,(R Z1344 u59 59),Z2396,Z3382⟩,⟨⟨(R u7 Z697 7),Z4146,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,(R Z2645 u123 123),Z3603⟩,⟨Z926,(R (R Z1825 u44 44) u52 52),Z2814,Z3826⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3969,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z571,(R Z4051 u100 100),Z571,Z571⟩,(R (R Z1401 u32 32) u60 60),(R u107 Z2425 107),Z3445⟩,⟨Z752,(R u96 Z1624 96),Z2712,Z3661⟩,⟨Z959,(R Z1900 u69 69),Z2841,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,Z1958,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),(R Z3992 u100 100),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1207 96),(R (R Z2297 u46 46) u61 61),Z3307⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,Z1434,(R u57 (R u50 Z2490 50) 57),Z3515⟩,⟨(R (R Z840 u89 89) u113 113),Z1693,(R u50 Z2760 50),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3930,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),(R u71 Z2002 71),Z2910⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,Z1283,Z2363,Z3337⟩,⟨⟨(R u70 Z668 70),Z4132,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3575⟩,⟨(R Z897 u114 114),(R Z1768 u43 43),(R Z2800 u114 114),Z3791⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3949,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),Z2040,(R Z3103 u123 123)⟩,⟨⟨(R u107 Z516 107),Z4034,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1356,Z2410,Z3388⟩,⟨⟨(R u7 Z704 7),Z4156,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1518 96),Z2682,Z3620⟩,⟨Z933,(R Z1875 u5 5),Z2821,Z3830⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3973 u60 60),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z578,Z4058,Z578,Z578⟩,(R u96 Z1407 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3469⟩,⟨Z769,(R u96 (R Z1634 u95 95) 96),(R Z2726 u61 61),Z3670⟩,⟨(R Z974 u52 52),(R u6 Z1912 6),Z2846,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3909,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,(R u7 Z1968 7),Z2889⟩,⟨⟨(R u65 Z405 65),Z4000,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),Z2304,Z3311⟩,⟨⟨(R Z628 u69 69),Z4086,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),(R u57 Z2499 57),Z3545⟩,⟨(R u50 Z854 50),(R u50 Z1699 50),Z2767,Z3762⟩⟩,⟨⟨⟨Z163,(R Z3934 u60 60),Z163,Z163⟩,(R u6 Z1071 6),Z2011,(R u57 Z2928 57)⟩,⟨⟨Z474,Z4018,Z474,Z474⟩,(R Z1293 u58 58),(R Z2376 u106 106),Z3352⟩,⟨⟨(R u70 Z676 70),(R Z4137 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,(R (R Z2618 u52 52) u59 59),Z3586⟩,⟨Z903,(R u107 Z1786 107),Z2806,Z3805⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3955 u100 100),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),(R Z2060 u100 100),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,(R (R Z1373 u95 95) u123 123),(R u107 Z2415 107),Z3424⟩,⟨⟨(R u71 Z721 71),Z4160,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1523 96),(R (R Z2697 u100 100) u114 114),Z3645⟩,⟨Z942,Z1881,Z2833,Z3837⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3977,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1163,(R u107 Z2214 107),Z3292⟩,⟨⟨Z586,Z4062,Z586,Z586⟩,Z1411,(R (R Z2460 u44 44) u64 64),Z3477⟩,⟨(R u96 Z781 96),(R u96 (R Z1638 u95 95) 96),Z2742,Z3707⟩,⟨Z978,(R u6 Z1924 6),Z2853,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
