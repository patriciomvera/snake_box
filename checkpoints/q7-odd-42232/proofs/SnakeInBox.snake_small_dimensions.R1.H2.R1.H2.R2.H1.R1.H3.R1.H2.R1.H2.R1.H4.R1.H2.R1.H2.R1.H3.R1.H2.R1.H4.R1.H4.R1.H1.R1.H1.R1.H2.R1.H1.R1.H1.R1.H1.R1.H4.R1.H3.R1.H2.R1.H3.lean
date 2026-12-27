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
private def s2475457 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 31338833158153) (lf 58829979607107) (lf 139104396091565)) (node (node (lf 1433745) (lf 14630821978) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 114912858317001) (lf 9445818464107210014896)) (node (node (lf 10330428900450345598984) (lf 2031633) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416524441) (lf 1135028616763637916) (lf 3350935)) (node (node (lf 10625756950164884652048) (lf 128656283091016) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4765294659) (lf 1612345298024710182) (lf 3375413))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (lf 58827831877675) (lf 5436448843) (lf 69826438324327)) (node (node (lf 1712273) (lf 10201653272) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 6107586627) (lf 16712016089)) (node (node (lf 10404224882845128286226) (lf 16644243480) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064504365) (lf 15101321375) (lf 3326221)) (node (node (lf 11208532131) (lf 138553498501216) (lf 11208532131) (lf 11208532131)) (lf 5167980613) (lf 128108608430249) (lf 3473723))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 8707854109071898132676) (lf 140203773485287)) (node (node (lf 3556941843) (lf 15704342535) (lf 3556941843) (lf 3556941843)) (lf 11363464596172608782356) (lf 15101272265) (lf 210015244632158)) (node (node (lf 4093911069) (lf 102266661453876) (lf 4093911069) (lf 4093911069)) (lf 12685058221) (lf 193520556703776) (lf 3490073)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 127007083520195) (lf 13355938164705535475786) (lf 3490121))) (node (node (node (lf 1417361) (lf 1106053) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 30238650327059) (lf 12214255633) (lf 30238650327059) (lf 30238650327059)) (lf 31339772813337) (lf 122610379350219) (lf 17249050873)) (node (node (lf 6375596059) (lf 131953610063926) (lf 6375596059) (lf 6375596059)) (lf 12550856863) (lf 811043) (lf 3195173)) (node (lf 96218610196643) (lf 128106595147973) (lf 7315742797) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 10920724715757726105608) (lf 120410416455883) (lf 1135037413930401964)) (node (node (lf 1695879) (lf 15436128358) (lf 1695879) (lf 1695879)) (lf 11216124826914660876304) (lf 132506252353743) (lf 9445818463007429755056)) (node (node (lf 7969822190145161576596) (lf 17046683665) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150418326558640242840) (lf 53332690034719) (lf 3514795)) (node (node (lf 10805813401) (lf 139651399532616) (lf 10805813401) (lf 10805813401)) (lf 6644392003) (lf 128108608413863) (lf 3506485))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (lf 10994736874783114616866) (lf 7315529805) (lf 69826438291535)) (node (node (lf 3422724115) (lf 12080701492) (lf 3422724115) (lf 3422724115)) (lf 3959840803) (lf 22817685524) (lf 1153058409375531192)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 14967070879) (lf 3260687)) (node (node (lf 1351717) (lf 16644882534) (lf 1351717) (lf 1351717)) (lf 112713432342723) (lf 136904835670185) (lf 3309885))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 6376005711) (lf 140203773485231)) (node (node (lf 3557007381) (lf 2031623) (lf 3557007381) (lf 3557007381)) (lf 12148056213) (lf 14564270233) (lf 210015244632158)) (node (node (lf 10537361557) (lf 126455917625396) (lf 10537361557) (lf 10537361557)) (lf 16980091037) (lf 123709890961617) (lf 3244315)) (node (lf 810742502202318980) (lf 13893165251) (lf 131407546245323) (lf 3244363))) (node (node (node (lf 1417373) (lf 10200743941) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 16040845519) (lf 1657386792527724592)) (node (node (lf 10268893331) (lf 13422362641) (lf 10268893331) (lf 10268893331)) (lf 1405154423310975000) (lf 122060556427418) (lf 141303956250849)) (node (node (lf 1319071) (lf 109963645616186) (lf 1319071) (lf 1319071)) (lf 17114259631) (lf 7181459491) (lf 3375401)) (node (lf 100617059360931) (lf 128107132035269) (lf 7584194605) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 129207314784459) (lf 69826572574827)) (node (node (lf 927837191354318982) (lf 16107217008) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686313) (lf 132506252353737) (lf 203416228479026)) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (lf 1414163272303001626) (lf 69825364451359) (lf 3211529)) (node (node (lf 1335331) (lf 131956025983066) (lf 1335331) (lf 1335331)) (lf 13624729795) (lf 127558852591782) (lf 3424567))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 14832738507) (lf 140203907735787)) (node (node (lf 82814444134824463330082835) (lf 12483354682) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661834789) (lf 14967054535) (lf 25502392380)) (node (node (lf 120409073868947) (lf 123156577386536) (lf 120409073868947) (lf 120409073868947)) (lf 12685107381) (lf 9371954918371161129118) (lf 3522835)) (node (node (lf 29140078370853) (lf 16644915306) (lf 29140078370853) (lf 29140078370853)) (lf 112163609419908) (lf 1117020816129196200) (lf 3162439))) (node (node (node (lf 237585) (lf 3383707) (lf 237585) (lf 237585)) (lf 11611234469) (lf 7449731147) (lf 9372026984762366017710)) (node (node (lf 99516339626131) (lf 17046683655) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501828646) (lf 136904298930329) (lf 141304359002353)) (node (node (lf 12684861589) (lf 138550545711156) (lf 12684861589) (lf 12684861589)) (lf 1532063) (lf 9445746397716005191888) (lf 3178785)) (node (lf 30239724216359) (lf 8486430125394151096454) (lf 1071986469458493610) (lf 3178833))) (node (node (node (lf 253969) (lf 12080021509) (lf 253969) (lf 253969)) (lf 16040468655) (lf 62128917192783) (lf 141303419363561)) (node (node (lf 10671546515) (lf 15033171985) (lf 10671546515) (lf 10671546515)) (lf 16711622839) (lf 123709890977997) (lf 3162371)) (node (node (lf 1302679) (lf 128655343566906) (lf 1302679) (lf 1302679)) (lf 1548449) (lf 195720318304324) (lf 3522857)) (node (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 8389500973) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 981897982156300482) (lf 62129856897103)) (node (node (lf 663569) (lf 16912523388) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 8855446076609906933904) (lf 16913465524)) (node (node (lf 50029725442067) (lf 123155503644696) (lf 50029725442067) (lf 50029725442067)) (lf 103916399583387) (lf 140202833862875) (lf 3195149)) (node (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (lf 4899512387) (lf 132506789404873) (lf 3309881))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 15906513101) (lf 132507192058063)) (node (node (lf 84672462880915) (lf 15033171975) (lf 84672462880915) (lf 84672462880915)) (lf 33538930286613) (lf 14899937430) (lf 16980484317)) (node (node (lf 2214830107) (lf 16644374568) (lf 2214830107) (lf 2214830107)) (lf 103916399665325) (lf 1585320401457250336) (lf 3227927)) (node (node (lf 88253503491431971867082756) (lf 138554572243056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 56630151012419) (lf 61030211084363) (lf 3375433))) (node (node (node (lf 630813) (lf 3506559) (lf 630813) (lf 630813)) (lf 15906349229) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 810733705035423876) (lf 11274616849) (lf 810733705035423876) (lf 810733705035423876)) (lf 12282290327) (lf 52232909905947) (lf 17249067257)) (node (node (lf 1302559) (lf 119858981978166) (lf 1302559) (lf 1302559)) (lf 2089143) (lf 9445746396616225063072) (lf 3424547)) (node (lf 56628540137507) (lf 12101424440460528091144) (lf 7584194667) (lf 3375445))) (node (node (node (lf 647199) (lf 12482723845) (lf 647199) (lf 647199)) (lf 1433767) (lf 62128917192777) (lf 132507057856721)) (node (node (lf 1253401) (lf 15704342545) (lf 1253401) (lf 1253401)) (lf 12416622761) (lf 139103053766813) (lf 3227907)) (node (node (lf 53328528793629) (lf 139650460008506) (lf 53328528793629) (lf 53328528793629)) (lf 12685090993) (lf 195720318058532) (lf 3309867)) (node (lf 1384489) (lf 8560262142083443753096) (lf 132507057873069) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (lf 89462576903014139050622984) (lf 12175256455500821782594) (lf 1135039063399416012)) (node (node (lf 1695889) (lf 15033171973) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 123709085573325) (lf 8892402629997261095088)) (node (node (lf 10330428900450345582600) (lf 2031761) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622825) (lf 1135030266232406172) (lf 3416479)) (node (node (lf 123705863954589) (lf 131954818023496) (lf 123705863954589) (lf 123705863954589)) (lf 5033730115) (lf 1612349146650951718) (lf 3391797))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (lf 58827831894059) (lf 5167996997) (lf 61030076833871)) (node (node (lf 1204243) (lf 11274616839) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 6107586579) (lf 16712016057)) (node (node (lf 10404368998033204142098) (lf 138548666662936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504349) (lf 140202833862863) (lf 3162383)) (node (node (lf 11476967587) (lf 139653010145376) (lf 11476967587) (lf 11476967587)) (lf 5167980613) (lf 136905372803273) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703019) (lf 1695823) (lf 131407411994831)) (node (node (lf 29139004497941) (lf 15704580202) (lf 29139004497941) (lf 29139004497941)) (lf 11363446580124630417428) (lf 16711950553) (lf 25636626542)) (node (node (lf 4093878293) (lf 109963242962996) (lf 4093878293) (lf 4093878293)) (lf 12685058205) (lf 123710025212113) (lf 3522841)) (node (lf 774711505958748292) (lf 13893181639) (lf 13355938164705535475754) (lf 3539273))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 10256524826167014998022) (lf 12215001142) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339772715033) (lf 122610379350171) (lf 141304224686305)) (node (node (lf 6375596055) (lf 16644489270) (lf 6375596055) (lf 6375596055)) (lf 17114292407) (lf 7181492323) (lf 3227941)) (node (lf 127004935774371) (lf 119311039013063) (lf 7315742765) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (lf 10920724719606218145800) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 1433759) (lf 15704342533) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 123709085556937) (lf 811091)) (node (node (lf 7969822186296669536392) (lf 17046839422) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 69825498701903) (lf 3547567)) (node (node (lf 15100813469) (lf 123159932829786) (lf 15100813469) (lf 15100813469)) (lf 97322144410151951708749891) (lf 131407143297191) (lf 3522869))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (lf 10994736881380318609451) (lf 7315497029) (lf 69826438291503)) (node (node (lf 5570207763) (lf 12214255623) (lf 5570207763) (lf 5570207763)) (lf 3959840787) (lf 186922480205844) (lf 2072701)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810925) (lf 140202699612367) (lf 3293455)) (node (node (lf 29139809902627) (lf 138553901154406) (lf 29139809902627) (lf 29139809902627)) (lf 918844288368394372) (lf 1117024664621465800) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 3506557) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009381) (lf 7449747535) (lf 140203773452495)) (node (node (lf 83417800140907063963435012) (lf 2031751) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 16711884953) (lf 17114718431)) (node (node (lf 14832345243) (lf 128654940913716) (lf 14832345243) (lf 14832345243)) (lf 9298010295745849426076) (lf 123709890961569) (lf 3277083)) (node (lf 1368103) (lf 127007486173379) (lf 130307900137643) (lf 3260747))) (node (node (node (lf 1679517) (lf 10201636888) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 8781650092566125297862) (lf 132507192107241)) (node (node (lf 100615985504407) (lf 13422960712) (lf 100615985504407) (lf 100615985504407)) (lf 12416639157) (lf 999920078253801626) (lf 17249018097)) (node (node (lf 10671579287) (lf 119859250413626) (lf 10671579287) (lf 10671579287)) (lf 17114259615) (lf 7315677253) (lf 3408169)) (node (lf 127005338427555) (lf 128107668906181) (lf 68727060930637) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 120410416439491) (lf 62129856929871)) (node (node (lf 139273) (lf 2031621) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 8265082710607389065360) (lf 2072825)) (node (node (lf 32437673631771) (lf 102264782405656) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272302936090) (lf 12913153249393756454942) (lf 3227913)) (node (node (lf 2617548835) (lf 16644784218) (lf 2617548835) (lf 2617548835)) (lf 111063963566275) (lf 1071984270166769830) (lf 3473719))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 15906480331) (lf 132507192090831)) (node (node (lf 10134659219) (lf 13422362631) (lf 10134659219) (lf 10134659219)) (lf 33538661834773) (lf 14564253847) (lf 208915598770236)) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107373) (lf 1843297) (lf 3227925)) (node (node (lf 3020234789) (lf 138554169589866) (lf 3020234789) (lf 3020234789)) (lf 1630279) (lf 1117024664621220008) (lf 3211591))) (node (node (node (lf 368657) (lf 3408255) (lf 368657) (lf 368657)) (lf 15906218155) (lf 6375989319) (lf 8855513644349823500462)) (node (node (lf 99516339658901) (lf 17046757502) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 136903761928345) (lf 17249067261)) (node (node (lf 14832345237) (lf 139650057355316) (lf 14832345237) (lf 14832345237)) (lf 2089147) (lf 9445746397716005191840) (lf 3211553)) (node (lf 56628003282983) (lf 1646665) (lf 129758144315562) (lf 3211601))) (node (node (node (lf 385041) (lf 12080685108) (lf 385041) (lf 385041)) (lf 11745452199) (lf 53331750395977) (lf 132507192074449)) (node (node (lf 12282159251) (lf 15033573472) (lf 12282159251) (lf 12282159251)) (lf 101717107875993) (lf 139103322218715) (lf 3187075)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (lf 1515697) (lf 195720318304292) (lf 3195179)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 110016824881924623630434348) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3539307) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 1053955576194228418) (lf 62129856897071)) (node (node (lf 1187977) (lf 17046683653) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 745555) (lf 17249018089)) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (lf 12550758555) (lf 123710025195679) (lf 3244301)) (node (node (lf 3422871587) (lf 128657893703776) (lf 3422871587) (lf 3422871587)) (lf 5167947843) (lf 132506789404841) (lf 3359035))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 14832738501) (lf 132507192058031)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 31339638464533) (lf 14497136790) (lf 16980484285)) (node (node (lf 1946378261) (lf 138549740404776) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 193520556818464) (lf 3375385)) (node (node (lf 95119098552483) (lf 139654083887216) (lf 95119098552483) (lf 95119098552483)) (lf 12027628456416746422278) (lf 61030211084331) (lf 3408201))) (node (node (node (lf 630829) (lf 3539327) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 14966989007) (lf 1974385)) (node (node (lf 1237015) (lf 11275477032) (lf 1237015) (lf 1237015)) (lf 101167352037526) (lf 1558297154224275530) (lf 17249067249)) (node (node (lf 2214846487) (lf 123157516910646) (lf 2214846487) (lf 2214846487)) (lf 2089135) (lf 843875) (lf 3457315)) (node (lf 56628540203047) (lf 1477220814650114056) (lf 68727060930667) (lf 3391829))) (node (node (node (lf 647215) (lf 12483338298) (lf 647215) (lf 647215)) (lf 16040452263) (lf 101553310987325458780586000) (lf 132507057856689)) (node (node (lf 18143619768341) (lf 15704662122) (lf 18143619768341) (lf 18143619768341)) (lf 12416622745) (lf 139103322218701) (lf 3260675)) (node (node (lf 53328528793625) (lf 119860189937736) (lf 53328528793625) (lf 53328528793625)) (lf 12685025441) (lf 1892455) (lf 3178801)) (node (lf 26940786663461) (lf 1663051) (lf 139104127639757) (lf 3375461))))) (node (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (lf 10920724719606218145828) (lf 12175328513094859710530) (lf 1135039063399415980)) (node (node (lf 1302663) (lf 15033475168) (lf 1302663) (lf 1302663)) (lf 11215841098488869093392) (lf 123709085573321) (lf 9445818464107209818288)) (node (node (lf 119307817394327) (lf 16912449553) (lf 119307817394327) (lf 119307817394327)) (lf 16711622809) (lf 1826911) (lf 3449251)) (node (node (lf 10805829785) (lf 16644636744) (lf 10805829785) (lf 10805829785)) (lf 5033746499) (lf 131407277777095) (lf 3424565))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (lf 58827831861283) (lf 7315497035) (lf 69826438324303)) (node (node (lf 1543675923) (lf 11275395112) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 5570600981) (lf 16711884985)) (node (node (lf 102815008792731) (lf 139648178307096) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 14967070927) (lf 3211535)) (node (node (lf 11476983971) (lf 128658296356966) (lf 11476983971) (lf 11476983971)) (lf 598085) (lf 136905372803241) (lf 3195197))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 5436465227) (lf 131407411994799)) (node (node (lf 1946361877) (lf 16107044871) (lf 1946361877) (lf 1946361877)) (lf 11363464594523139899412) (lf 15101272217) (lf 25636626526)) (node (node (lf 10478020867438799962132) (lf 119858847760436) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 16980091061) (lf 123710025113761) (lf 3162395)) (node (lf 810740302977712260) (lf 127007486189767) (lf 13355929156955920744490) (lf 3162443))) (node (node (node (lf 1286277) (lf 1089553) (lf 1286277) (lf 1286277)) (lf 3154468903) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 10256632915856606773254) (lf 12482723857) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 31339638497305) (lf 122610245001371) (lf 17249050865)) (node (node (lf 10805829787) (lf 138550679928886) (lf 10805829787) (lf 10805829787)) (lf 17114292399) (lf 6913024035) (lf 3162407)) (node (lf 127005338443943) (lf 128107132035271) (lf 8389533805) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 10920724719606218129416) (lf 120410282221763) (lf 1957999)) (node (node (lf 1695903) (lf 15704563818) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 132505178579145) (lf 811059)) (node (node (lf 7969822190145161576584) (lf 92369177608216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487963) (lf 69825498701855) (lf 3383707)) (node (node (lf 15100813465) (lf 126458467762266) (lf 15100813465) (lf 15100813465)) (lf 13356277955) (lf 130857454854342) (lf 3359031))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 14027432139) (lf 110620845065368920025317422)) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 186922480205844) (lf 25502392428)) (node (node (lf 120407194820755) (lf 109962437656616) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810909) (lf 17114587343) (lf 3326223)) (node (node (lf 2751766563) (lf 139653412798566) (lf 2751766563) (lf 2751766563)) (lf 109964384813188) (lf 1117024664621465768) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315365933) (lf 5302214727) (lf 140203773452463)) (node (node (lf 86321931657363) (lf 16912449543) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 136904298930377) (lf 140754603065566)) (node (node (lf 10805813397) (lf 131953475846196) (lf 10805813397) (lf 10805813397)) (lf 1532087) (lf 123709890896033) (lf 3490077)) (node (lf 30239321546787) (lf 15503777987) (lf 130857723322570) (lf 3293515))) (node (node (node (lf 1679533) (lf 11274616837) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 1712209) (lf 141303419363565)) (node (node (lf 10671562903) (lf 14630469649) (lf 10671562903) (lf 10671562903)) (lf 12416639145) (lf 120960977551514) (lf 17249018081)) (node (node (lf 1302683) (lf 123157785346106) (lf 1302683) (lf 1302683)) (lf 1144016572148727966) (lf 7315677221) (lf 3424553)) (node (lf 127005875298467) (lf 128106595131529) (lf 68727060930605) (lf 3277151)))) (node (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 129207314800843) (lf 62129856929839)) (node (node (lf 270353) (lf 2031749) (lf 270353) (lf 270353)) (lf 16174686381) (lf 8855378520966094717072) (lf 2039989)) (node (node (lf 50029859676187) (lf 109961363914776) (lf 50029859676187) (lf 50029859676187)) (lf 11584825526706189451290) (lf 15101321435) (lf 3293449)) (node (node (lf 2885984291) (lf 138553095848026) (lf 2885984291) (lf 2885984291)) (lf 1613893) (lf 130857387475110) (lf 3522871))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 14027432133) (lf 132507192090799)) (node (node (lf 10403094675) (lf 13422878792) (lf 10403094675) (lf 10403094675)) (lf 29140480991253) (lf 14966907031) (lf 17249050861)) (node (node (lf 981871590655615122) (lf 128654135607336) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107357) (lf 53332689952801) (lf 3277077)) (node (node (lf 3557105701) (lf 139653681234026) (lf 3557105701) (lf 3557105701)) (lf 56629748359235) (lf 1925227) (lf 3227975))) (node (node (node (lf 630801) (lf 3441023) (lf 630801) (lf 630801)) (lf 12684992677) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 702645114753925252) (lf 10200743953) (lf 702645114753925252) (lf 702645114753925252)) (lf 11437233557518980268054) (lf 1117015867454455960) (lf 141304358969585)) (node (node (lf 14832607389) (lf 102266795671606) (lf 14832607389) (lf 14832607389)) (lf 1499311) (lf 9445746397716005126304) (lf 3277089)) (node (lf 56628540153895) (lf 44535120453701) (lf 130857655943338) (lf 3244369))) (node (node (node (lf 647185) (lf 12214255621) (lf 647185) (lf 647185)) (lf 1433771) (lf 62127843418185) (lf 132507192074417)) (node (node (lf 12282224791) (lf 15435874321) (lf 12282224791) (lf 12282224791)) (lf 136901614297257) (lf 123709890977949) (lf 3195139)) (node (node (lf 1826975) (lf 16644522042) (lf 1826975) (lf 1826975)) (lf 2105529) (lf 195719646969892) (lf 3244331)) (node (lf 8486322024707362447494) (lf 8560262138234951729288) (lf 139104396091627) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 1053962173398221003) (lf 69826572574799)) (node (node (lf 1319057) (lf 17046741118) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 680003) (lf 17249018073)) (node (node (lf 50031738740763) (lf 128653061865496) (lf 50031738740763) (lf 50031738740763)) (lf 103366643761306) (lf 15101321423) (lf 3260685)) (node (node (lf 6644129827) (lf 131956428636256) (lf 6644129827) (lf 6644129827)) (lf 5167947843) (lf 136904835915977) (lf 3391803))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 15906480325) (lf 140203907735759)) (node (node (lf 1677893651) (lf 15435874311) (lf 1677893651) (lf 1677893651)) (lf 33538661720085) (lf 122060287819926) (lf 1153060608667254972)) (node (node (lf 4093878299) (lf 139649252048936) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 1585320401457250336) (lf 3408153)) (node (node (lf 99517145063587) (lf 16913465468) (lf 99517145063587) (lf 99517145063587)) (lf 12027736546106338197510) (lf 59930565173323) (lf 3424585))) (node (node (node (lf 9887797121271134814212) (lf 1105925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 16040730831) (lf 62129856946225)) (node (node (lf 30238247673875) (lf 12080021521) (lf 30238247673875) (lf 30238247673875)) (lf 1515577) (lf 1558297154224275482) (lf 17249067233)) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (lf 2089119) (lf 876643) (lf 3522851)) (node (lf 88859811084653856798556166) (lf 1477224663142154248) (lf 62129722712109) (lf 3424597))) (node (node (node (lf 9961593105864873607174) (lf 13422362629) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1958063) (lf 101553901283135817486237712) (lf 141303419314353)) (node (node (lf 10330428900450345598996) (lf 16107044881) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622837) (lf 139103322218653) (lf 3293443)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 1153024871049330848) (lf 1612349146651181126) (lf 3211569)) (node (lf 31338833174565) (lf 58829979623499) (lf 139104127639725) (lf 3391845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 12175328519692063703115) (lf 1080994218401956012)) (node (node (lf 1433735) (lf 15435874309) (lf 1433735) (lf 1433735)) (lf 11216124826914795126800) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 6789122479188201341064) (lf 16912621692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 69825498701915) (lf 3482023)) (node (node (lf 15100813471) (lf 138551887888456) (lf 15100813471) (lf 15100813471)) (lf 5570617411) (lf 131407277777063) (lf 3473717))) (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 5436448837) (lf 69826438324271)) (node (node (lf 1812111379) (lf 12080021511) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 22817685572) (lf 141303956185305)) (node (node (lf 120407194837147) (lf 98967321215016) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860077) (lf 17114587355) (lf 3244303)) (node (node (lf 93469629776035) (lf 131956831289446) (lf 93469629776035) (lf 93469629776035)) (lf 630853) (lf 132506789159081) (lf 3277117))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009387) (lf 5436465223) (lf 140203773485263)) (node (node (lf 3556974613) (lf 16107233392) (lf 3556974613) (lf 3556974613)) (lf 11363464596172608667668) (lf 16711885001) (lf 210015244632158)) (node (node (lf 10805813403) (lf 123157382692916) (lf 10805813403) (lf 10805813403)) (lf 16980091053) (lf 141302345490593) (lf 3195163)) (node (lf 810742502000967812) (lf 15503794375) (lf 13355938164155175485482) (lf 3195211))) (node (node (node (lf 1679493) (lf 1187973) (lf 1679493) (lf 1679493)) (lf 7449468971) (lf 16040714439) (lf 1657386792661942320)) (node (node (lf 87421443301523) (lf 12483436602) (lf 87421443301523) (lf 87421443301523)) (lf 1405154423445192728) (lf 122060556427466) (lf 17249050849)) (node (node (lf 10805829783) (lf 139650191573046) (lf 10805829783) (lf 10805829783)) (lf 17114292383) (lf 7181459523) (lf 3211559)) (node (lf 127005875314855) (lf 128107668906183) (lf 7584194637) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 128105521160359) (lf 129206375243971) (lf 62129856929895)) (node (node (lf 1695919) (lf 16107044869) (lf 1695919) (lf 1695919)) (lf 16174686383) (lf 132506252353741) (lf 679987)) (node (node (lf 7969822190145161560200) (lf 98966247473176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414163272303001642) (lf 69825364451407) (lf 3178761)) (node (node (lf 8264866511433774596240) (lf 128657491050586) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13624713411) (lf 130857454854310) (lf 3408183))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 13758980293) (lf 132507192090855)) (node (node (lf 3422773267) (lf 12482723847) (lf 3422773267) (lf 3422773267)) (lf 31339638579221) (lf 22817570836) (lf 208915598770236)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 11658617006051033448476) (lf 17114587295) (lf 3424531)) (node (node (lf 3557072931) (lf 131957099724906) (lf 3557072931) (lf 3557072931)) (lf 112163408068740) (lf 1080992019110232232) (lf 3391811))) (node (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686315) (lf 6375989323) (lf 9372026984762366017742)) (node (node (lf 99516071190675) (lf 16912539772) (lf 99516071190675) (lf 99516071190675)) (lf 31339772698647) (lf 123709622395033) (lf 141304359002361)) (node (node (lf 14832378013) (lf 16644472884) (lf 14832378013) (lf 14832378013)) (lf 1532079) (lf 123709622460577) (lf 3522845)) (node (lf 56627600613411) (lf 15503843527) (lf 130857723322538) (lf 3342667))) (node (node (node (lf 918828892453732484) (lf 11275378728) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450159) (lf 53331750412361) (lf 132507192107217)) (node (node (lf 12282175639) (lf 14630920282) (lf 12282175639) (lf 12282175639)) (lf 12416639129) (lf 122060489179290) (lf 17248952545)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (lf 1548473) (lf 7315431461) (lf 3457321)) (node (lf 127005875364007) (lf 128107668971721) (lf 8389501005) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 129207314768067) (lf 69826572574823)) (node (node (lf 401425) (lf 16912449541) (lf 401425) (lf 401425)) (lf 16174686377) (lf 8855446076609906966672) (lf 2072757)) (node (node (lf 32437539397651) (lf 119856968712216) (lf 32437539397651) (lf 32437539397651)) (lf 1414162721943142426) (lf 123710025195727) (lf 3178765)) (node (node (lf 3422855203) (lf 139652607492186) (lf 3422855203) (lf 3422855203)) (lf 4899512387) (lf 136905372803303) (lf 3178809))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 14832771277) (lf 140203907735783)) (node (node (lf 10403111059) (lf 14630838362) (lf 10403111059) (lf 10403111059)) (lf 33538930286629) (lf 14899937478) (lf 141304224653533)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (lf 16980091067) (lf 193520556818512) (lf 3211543)) (node (node (lf 3557138469) (lf 16644964464) (lf 3557138469) (lf 3557138469)) (lf 56630151028807) (lf 61030211084387) (lf 3342663))) (node (node (node (lf 368669) (lf 3473791) (lf 368669) (lf 368669)) (lf 15906218149) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 810733704834072708) (lf 10201735192) (lf 810733704834072708) (lf 810733704834072708)) (lf 1396146124410372118) (lf 1794139) (lf 141304358969569)) (node (node (lf 8117414157133615939732) (lf 109963377180726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1499295) (lf 9445746397715736690848) (lf 3359011)) (node (lf 56628003266595) (lf 1477224663142154308) (lf 1941613) (lf 3342673))) (node (node (node (lf 385055) (lf 12214902838) (lf 385055) (lf 385055)) (lf 16040452267) (lf 62128917192781) (lf 141303419347177)) (node (node (lf 6715326495144419672198) (lf 15436226662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 139103053766861) (lf 3219847)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 2105505) (lf 1603340847549022244) (lf 3260715)) (node (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 132507057873101) (lf 3490145)))) (node (node (node (node (lf 73733) (lf 3162479) (lf 73733) (lf 73733)) (lf 32438613270563) (lf 1679437) (lf 69826572574767)) (node (node (lf 1450129) (lf 10200743943) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 679955) (lf 17249018041)) (node (node (lf 50031738707987) (lf 131951596797976) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 17114603743) (lf 3293453)) (node (node (lf 87650737709102135901454371) (lf 16644833376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 565315) (lf 136904835915945) (lf 3440955))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 15906611405) (lf 140203907735727)) (node (node (lf 1946329107) (lf 15436144742) (lf 1946329107) (lf 1946329107)) (lf 11363464596172608782372) (lf 14899789974) (lf 2089087)) (node (node (lf 2214830101) (lf 100067638165556) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 1585320401457250336) (lf 3424537)) (node (node (lf 99517413499043) (lf 17047683198) (lf 99517413499043) (lf 99517413499043)) (lf 13490512067) (lf 61030076801067) (lf 3457353))) (node (node (node (lf 1286289) (lf 1089543) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 13893198023) (lf 1657386792662171728)) (node (node (lf 30238650343447) (lf 12080783412) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813353) (lf 1558295504352788506) (lf 141304224751857)) (node (node (lf 2080595991) (lf 128655075131446) (lf 2080595991) (lf 2080595991)) (lf 12550856879) (lf 811075) (lf 3178789)) (node (lf 88859811120685952352403462) (lf 1477224663142137864) (lf 8389501035) (lf 3473749))) (node (node (node (lf 1302673) (lf 13422862408) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 101553901350691461298487312) (lf 9445818464107210014928)) (node (node (lf 10330428896601853558792) (lf 16107315312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614280873) (lf 1008927827197264028) (lf 3326211)) (node (node (lf 10625473221738958618640) (lf 126457259802696) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1597507) (lf 1612349146651181094) (lf 3309873)) (node (lf 31339370061863) (lf 58829979639883) (lf 139104396091597) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17324e1c0ef0975 0x1c1442349c5871e 0x1f24e4c6ad138f 0x20fc39249cb8e4a) (w 0x2736003807d0dea 0xe4a4e7c1d903b6 0xf1c25b49d18826 0x105429584e693a7)) (q (w 0x17f42fd806e93ab 0x2766428878c93af 0x174378883d0e2d 0x3244eec00713b7) (w 0x174a4f0c0c113bf 0x1bc400349e3882e 0x279637980c10de3 0x1c624f3c60f0afd))) (q (q (w 0x1c9438cc05d0dee 0x27ae13c81a693d3 0x1ba4f6c4c90975 0x173c2ea82590866) (w 0x27c627b806e93df 0x276e00381b713b5 0x1a4f9c70d0fb1 0x75416849f58dea)) (q (w 0x27e60da893093ef 0x15c44fdc7071001 0x27fe09884e893fb 0x1e4c500c82b1019) (w 0x2816168857f1407 0x1b4631e86d10d99 0x171a503c43309d9 0x1b543664a098aba)))) (q (q (q (w 0x283613e80909417 0x2104409c8511025 0x15742ef85c0941f 0x284e31785d49423) (w 0x28560f1859f0b21 0x285e2ae85d90b85 0x283250cc23b0ba9 0x97c1134a0d88ce)) (q (w 0x1bd42af80069437 0x126c3484a1d8dee 0x28862ad8572943f 0x201a511c3a50ae9) (w 0x289e3c08a2590a2 0xb7c0ea82c30b02 0xc9415f4a298536 0x20843bb4a2b853a))) (q (q (w 0x1ed641c87b48eef 0xf1c2c84a2d8e4e 0x28c641d8854945f 0x21c23e0c7090f81) (w 0x841614a338586 0x1c343cd4a358046 0x15d251bc30f0f37 0xedc2be4a398ab6)) (q (w 0x28f629384be9477 0x213a51fc5e5111d 0x27ec3c34a4190a2 0x291652087b89487) (w 0x11e430b83df0d86 0x292642287da948f 0x1fe43c44a4b8f76 0xb0c527c7e1149b))))) (q (q (q (q (w 0x200441587de94a3 0x1f8252ac4ab14a7 0x29662558a578e12 0x86252dc34700dd) (w 0x1e2a52ec303052e 0xa5c1be478b8e16 0x2986248855694bf 0x2022531c5050971)) (q (w 0x1da41044a658e06 0xb6a3b4c78d0e1a 0x29a617a8a6783ce 0x12ba535c8451085) (w 0x13ba536c0250042 0x20b2537c525082a 0x29c6348878110a2 0x19823b7c7070edd))) (q (q (w 0x29ce427870d1046 0x29d6386884f0d89 0x17945104a778f02 0x1d1e41f874694f3) (w 0x1c9603e81230e4a 0x29ee36284550d85 0x1b0a3a2c83d0e89 0x1fe43a04a7d9462)) (q (w 0x29fe300806e8e83 0x1eec3fec8450ff9 0x8434a8a329503 0x145425c4a338046) (w 0x1e0e42287829507 0x15f2225c44b0d81 0x27cc4274a858766 0x2a2613c8090950f)))) (q (q (q (w 0x12ec16d817508ca 0x2176431885d0972 0x218e3608a410fe1 0x1b32545c3c70b19) (w 0x2a3e2968a8d8c96 0x2a462ad86170afd 0x15f2549c55b0b01 0x2a5e30b8a958ab6)) (q (w 0x1e1254cc9c70fb9 0x17fc53f4a9b938e 0x2a762ff868894ff 0x2a7e01280231471) (w 0x213c38687fb0ae9 0x1ac2551c6c31543 0x29043fd4aa59536 0x1db641d876c954f))) (q (q (w 0x1dc2554c6290d81 0x1794356470b8e16 0x1c14555c8470ee3 0x9401084af0fba) (w 0x1b843758897111e 0x21e41a68874955b 0x1e245198a2b0536 0x21c444b87e10e12)) (q (w 0x8c34a869314da 0x9400f8a468e13 0x1f6c42287f29467 0x291e54083de8fb7) (w 0x29a4540ca9f110d 0x1c1c43a886d1002 0x21c43ef82e105ca 0x36c384869514da)))))) (q (q (q (q (q (w 0x201c42887b88e13 0x29a61928310900f 0x1c0603e87010e59 0x112a396c2f914bd) (w 0x1c24449444b8892 0x297e2f286ae8e13 0x2a023d2c83f0f49 0x28943fd4a818b2e)) (q (w 0x1c241828868955f 0x2ab655688929563 0x28fe5408a3f0af1 0xb0c3c387071002) (w 0x21d4349829b112e 0x132c558885d0d52 0x36c01280230042 0x1a54438870910d2))) (q (q (w 0x21d63188a0a90bb 0x225c0128023147d 0x2ab442e4a3f8d26 0x2904420485d9126) (w 0x2ab636286ad1503 0x12e42828ab18bca 0x1c2443480db0996 0x1bac44b889b111e)) (q (w 0x2ace44986e10db2 0x1aa438484cb10d1 0x1f7c536470985ba 0x1c2451f88010e0e) (w 0x28fe0e582da8e13 0x2ad6386884f0d91 0x1c2255bc7fb0c2e 0x1c26449885d1566)))) (q (q (q (w 0x1f7c38388010ae9 0x20060e5858e8e0f 0x165242ec5df1115 0x18e42c64ab38396) (w 0x2aee0c6810c9573 0x147455ec3c30979 0x1efe41587be957f 0x12ea560c1e1042d)) (q (w 0x9c433f4ac38786 0x166c3444ac58d12 0x2b2630686c0958f 0x1542565c3c70975) (w 0x1a2c5114acd8a3a 0x2b461e2858c959f 0x27c2569c4cf0aad 0xf8c25f49f189f2))) (q (q (w 0x141c4c943e38972 0xb94020810295ab 0x284304868895af 0x1a1a031c06100c6) (w 0x10ec1d74ad98c76 0x164431d81f095b7 0x2b7600c83cd0b1a 0x18ec31c80f50121)) (q (w 0xf3456e858d097e 0x1bc27e860895bb 0xf3c55c4adf887e 0x1b341ae8a0c9573) (w 0x62c27e855295c3 0x18ec0f5858e95c7 0x296e1a48a5a95cb 0xdf2573c1e70431))))) (q (q (q (q (w 0xb0c16282dd063e 0x1c3442786c295d3 0x1ac4576c84115d7 0x26a431789b095df) (w 0xeba578c55b0aba 0x1f12579c38f085e 0xff44ee47c5907a 0x136c08d811f0802)) (q (w 0x2bd6110822509ba 0x15c457bca53094d 0x1ffa57dc3a515f3 0x2bfe2b88afd9392) (w 0x31c1604b01874a 0x2c162ef86ac9607 0x15c2378c6f30de1 0x31c25446f3874a))) (q (q (w 0x2c2637988ea960f 0x163238bc71700b9 0x17643794b0b8b42 0x2c3e06182c0961b) (w 0x171c2e184250805 0x27a64f4807c9623 0x1bde37b839f13e9 0x1bd24fac17d01f9)) (q (w 0x17642b846f5907e 0x1e4258ac55d1627 0x1cea58bc2d114fa 0x15c239dc78d10a2) (w 0x1e362ae85e1074e 0x2c6624e849f13b9 0xdf21d1c3a30ae1 0x18842bf4b1b85d6)))) (q (q (q (w 0x2c7e23c8668963b 0x1ffa590c4790cbd 0x27cc41649c7938e 0x27ce24d8a1f0956) (w 0x15ca591ca990d65 0x2c9642387050ffe 0x15ca593c6210af9 0x213c3868b298ff6)) (q (w 0x1bcc1d28a549657 0x2cbe20d84ee965b 0x285a598c55d0ae5 0x7b42c84b3395ea) (w 0x2cde0f68594966b 0x1b0259cc6e50d09 0xe942534b3b8c22 0x2cfe0da82c2967b))) (q (q (w 0x1ac25a0c1b51471 0x20b43484b43863e 0x2d1614d882d8e1a 0x2d1e2ad81d90afd) (w 0x288a5a4c0ef0219 0x2d2e0da82bf1486 0x21545a6c83b1015 0x1e4641d8790969f)) (q (w 0x2d4e1688b5190aa 0x1a442bf8a65105d 0x2d5614d8a6583aa 0x14da5abc6931205) (w 0x7542bf4b5988f2 0x2d7606382c296b7 0xf1c2ce84c707ed 0x1f25afc0a10136))))))) (q (q (q (q (q (q (w 0x175c2b84a2d945a 0x1c1442a86c096c3 0x6d451047059016 0x183c2b1857c96c7) (w 0x2d9e17b810c96cb 0x1b025b4ca6b0fe5 0x2db63568b6b9502 0x17325b7ca810d61)) (q (w 0x21043b84b718cae 0x208a386c84f0e1a 0x213e32f884f10a2 0x1ab25b9ca251081) (w 0x1a12381c7031086 0x18a5bac8fb0c62 0xc943584063813e 0x2de642386b096ef))) (q (q (w 0x2cba552caa5057d 0x1ab2597c0170262 0x1fe43fb4b7b8bb6 0x2df630686848fef) (w 0x1ca4410875502fd 0x20342be4b7f80fa 0x1c9c03e480d9056 0x2e062ec8b308e4f)) (q (w 0x29363f08a4d0581 0x199c414c82b1051 0x78c2c74b8390ae 0x1a0c31788fa970b) (w 0x28404f85d70bbe 0x2a5c5a786c4970f 0x1b0451888309713 0x156c30b8a318d22)))) (q (q (q (w 0x1a142fa88fa9717 0x28404f860d0c42 0x2e3636986cc91f7 0x2e3e23c83a507ad) (w 0x1bca5c8c3a5095d 0x12fa5c9c55b0bca 0x2e5600b83cd01ee 0x1b325cbc5e50cbd)) (q (w 0x1eb43ca4b998db6 0x2ace3068ab28f2b 0x1ef25cdc1410a75 0x1b6436647bd9076) (w 0x20364068856973b 0x1ffa39fc83b0e7d 0x2c9435647ff9076 0x294e5298570973f))) (q (q (w 0x197c5d0c7031049 0x129c4e487dc9747 0x20ec3ee49c9874a 0x27262f289c88fbb) (w 0x1b325d2c6411739 0x292c2534ba78d9e 0x280e50182d09497 0xafa383c707094d)) (q (w 0x20f440f4ba9853a 0x2e6631b8b98903f 0x2abe2be8aaf0ae1 0xafa5d5c38f0835) (w 0x27f44194bad9486 0x1c8e41e872293fb 0x2ebe2ad855d1349 0x2425d8c171097d))))) (q (q (q (q (w 0x2eb45b14bb39196 0x27f450f4bad836a 0xa6c4aa49fd874a 0xe943834bb5853a) (w 0x2cf25dcc1b5176f 0x1fe441a4b3d8936 0x2a223f0c7e1143e 0x280c2be4a1f8076)) (q (w 0x158c5024a0383aa 0x20be4178690940b 0x2a261d2849b15f1 0x124a57cc55b15f5) (w 0x176c32f4afb8872 0x1ba5ddc4790c1e 0x202a27ec4fb09fa 0x213c361480b94fa))) (q (q (w 0x1fd45cd86b0909f 0xa8c1884a7d908e 0x1ec641e87b09737 0x180e301806d0c09) (w 0x2092302c5d70b9d 0x15fa5dec6af14d6 0x12443434bbf8ab6 0x16a43544bc18dde)) (q (w 0x5940a3818e9787 0x2f1628284b682cb 0x1b025e3c3bf0975 0x131c3544bc98c42) (w 0x18342c64bcb8b52 0x2f3e54086ae979b 0x35a5e8c1a3038d 0x1aa25e9c0b50292)))) (q (q (q (w 0x16425eac5a909a6 0x1bd40034bd783ca 0x2c2e1e38b0a8deb 0x297a2a7c54f0d11) (w 0x15c2421c8451086 0x1fbc38f4bd98d16 0x179458f471f80ba 0x2f6e28686c4963f)) (q (w 0x1ac25eec26905a1 0x1c8c03e4bdf865a 0x17dc2fc806e8e47 0x2f8e247855497c3) (w 0x1e1240ac8451029 0x12408747859076 0x2066415881897cb 0x17325f3c41508d5))) (q (q (w 0x1a225f4c4150c86 0x1a1a5f5c68108ba 0xdf25f6c46908b6 0xf3c2ca4bef8312) (w 0x2fce24083f097e3 0x4325fac41509cd 0xb45794bf78092 0x2eae2178baa95e7)) (q (w 0x5925e9c02917a5 0xac0e24165813a 0x70e01581c2838b 0xec20e3c02b038d) (w 0xb41d543b1805a 0xebe01683ae8757 0x7da0f9c03b03e5 0xac0e441f78076)))))) (q (q (q (q (q (w 0x36601480d88393 0x7d20f8c03b03e1 0xe407b41f58076 0x283601e8a0c81ef) (w 0x286a0c7c09d031d 0xdc02642438486 0x12e01b804a809b 0x35a14cc09f0531)) (q (w 0xa406a40d78052 0x1256050849481ab 0x124a24bc0a1092d 0xdc02744938142) (w 0xeb601683ac809f 0x12621e8c03d07a1 0xb456d44998142 0x2b6e0508afa9437))) (q (q (w 0x32a57dc25117a1 0x7c02340cb8042 0x11f604c847c808f 0x10a23fc09908fd) (w 0x7c0224043803e 0x11ee04c847a808b 0xeea1dec0350779 0xcc0ef43bb806a)) (q (w 0x77601981dc83bf 0x6e2072c03101c9 0x25c14241b98046 0x60604a8180850b) (w 0xa220bfc09502fd 0x25c1434289812e 0x38e01880e2850f 0x2f52571c6e715c5)))) (q (q (q (w 0xf45704bd1860e 0x2e560098b9495c3 0x2b724e7c033139d 0x156c5574add8026) (w 0x2e7e2f28b9e955f 0x1a5eac55d13f9 0x1bec00346f98df2 0x1bf637e80068df7)) (q (w 0x172003c6ff000d 0x1c6c02e46ff8e3a 0x176390805c8e37 0x1f238ec72900f9) (w 0x1cc4058407d8e56 0x2c639780b08e43 0x512394c74d0289 0x1d5c0cf41458e9e))) (q (q (w 0x1cbe3ae819e8e57 0x67a398c759033d 0x1ebc1c5419f8eb6 0x1d3641986908717) (w 0x1a423a7c8310d21 0x20dc3484757906a 0x67e415819e8d23 0x1ca23acc7f90fd5)) (q (w 0x1eb43a147298ff2 0x1d6e3d687a28e87 0x512390c7ad0e41 0x1eb439741458f5a) (w 0x1d7642887e48e5f 0x1e72395c8510e55 0x21143f3479d908a 0xe2e422838a8f47))))) (q (q (q (q (w 0x2c23d6c845105d 0x20ec39840b19076 0x1d3e41d874e8e63 0x1d823b2c83d0ec9) (w 0x20fc3b94761907e 0x1ebe41f87c68ee7 0x1cca389c8390e25 0x20e439c47339072)) (q (w 0x1d8e41c87628e73 0x1f2a37cc8390df1 0x208437d47c79042 0x1bfe41086fe8df7) (w 0x1c5238ec8210e39 0x1fbc3e647158fde 0x1bf63f786fc8f97 0x1a03ec7ef00f9))) (q (q (w 0x1eac02e40078f56 0xe601c801a80bb 0x6a044c0890035 0xec00d4037806e) (w 0xf601e801a8077 0x6a042c0850035 0x22dc00d4087810e 0x1f36458801a8f57)) (q (w 0x6a3f2c8a50035 0x228400d47e7917e 0x1fbe454801a8fd7 0x6a3fcc8b50035) (w 0x234c00d48219186 0x20be465801a9057 0x6a418c8bb0035 0x22b400d4833919e)))) (q (q (q (w 0x6e463801a906b 0x242007c00f0121 0x4c04840118022 0x24643080908027) (w 0x10a023c02f008d 0xbc0224043805e 0x11e0498046808b 0x112021c0930085)) (q (w 0x9c02640458126 0x12e013804a809b 0x2bea027c027009d 0x9c01b48378056) (w 0x2464338090806f 0x1f323d5c8810f55 0x21bc3f247cd90f6 0x1f9e44487e68fcb))) (q (q (w 0x1fba3f5c86b0fd5 0x21fc3fc47ef90e6 0x208644688208ff3 0x20ba415c89d1055) (w 0x2214418482f912a 0x20ce44c88329063 0x6a41ac8771069 0x6cc510401b9122)) (q (w 0x173412985d49073 0x20ee0da8a2a84a7 0x20f62e682530c15 0x20fe01e803b0b29) (w 0x1aba422c06b0265 0x179441d88519536 0x93c2e74861864a 0x220641d893e90cf)))))))) (q (q (q (q (q (q (q (w 0x24e44ba8861129d 0x22860cf87929133 0x26ba027c09b009d 0x15c2452c5e50bbe) (w 0x177c2b848a98aba 0x22a44da48ad975e 0x22d630785c09163 0x22c445bc5df1369)) (q (w 0x22ee2b18b1c9163 0x22fe01e80390975 0x8f2461c5990b19 0x23c23085d504a6) (w 0x232e5f085cc918f 0x233e11d8be10b9d 0x1652469c6c5137d 0x177c4af4afb83d6))) (q (q (w 0x11dc23889e892bf 0x116c23283f6963b 0x2fee15182d097f3 0x5fa5fec7af0809) (w 0x31c378811d0ea2 0x137429d80a70276 0x2ffe254855f0ac2 0x1f743a787a30fee)) (q (w 0x300642a885310b2 0x2992601c0c7167d 0xe9c2534c058ab6 0xc843788717180f) (w 0x157c2b080c90182 0x1e0c3d682c31752 0x1eda604c29d1492 0x1f1c3aa4c0b800e)))) (q (q (q (w 0x1d523e3c17f080a 0x214a3aac17f0dfe 0x303e3628c0d8f5a 0x170a608c7390e4d) (w 0x304e3ae881315ea 0x1eaa60ac29d0f59 0x23bc009800f0022 0x26404a853e91df)) (q (w 0x305e23c83dc8a7f 0x1b0260cc4590925 0x18845184c1b90a6 0x2d445fd4c1d8ac6) (w 0x2d4636282df03aa 0x22ea60fc46d07ad 0x6c415f4c2183aa 0x11cc29b4c238642))) (q (q (w 0x74c0e789cc984b 0x30a60bf8540984f 0x14c2615c0ef0971 0x1a12616c46506ae) (w 0x22f44f44c2f852a 0xe041de4c3191ea 0x17cc02e881c9867 0x272c21587188be7)) (q (w 0x128c37c481d8aea 0x30de063890c986b 0x247a61cc0ef0211 0x12941614c3b96b2) (w 0x127c3784c3d8aea 0x11142024c3f893a 0x1f3c0bf853d0842 0x158437a80070ea6))))) (q (q (q (q (w 0x47c08e83890aba 0x137426d811b1883 0x141c5ff874e9887 0x224c46489930936) (w 0x1f743d187f70d26 0xa7442a885310b2 0x31c5288b0697ff 0x264a622c2e514a3)) (q (w 0xecc54b4c478d26 0x6ac0d88b189893 0x313630b86c29897 0x2ffc3628507188d) (w 0x233414e8c0097ff 0x1b14283849b112e 0x2ffe5ff89950a0e 0x300634584a50ae9))) (q (q (w 0xa746114c4f8586 0xe2421089dc9847 0x136c29b811b023e 0x1d7441687f309ba) (w 0x6ac0d887d91492 0x126c14e8a51160e 0x30260da8c0898a3 0x2704629c693137d)) (q (w 0x1a4c4d04bff97fe 0x18bc2c64c5597fe 0x2ffc62a899e98af 0x129c1d2894297ff) (w 0x2544349894e98ab 0x1c925ffcbff18b3 0x6d42bc472584ce 0x2d8c315881c98b7)))) (q (q (q (w 0x197a40ec1b50ab6 0x165262ec5e708ee 0x1041ef4c5f879a 0x4c007803a98c3) (w 0xc8c06482c098c7 0x8c42e74c65853a 0x12742b3874e98cf 0x197c1408b1c8acf)) (q (w 0x131c1fc4c698cc2 0x31b60af82d298d7 0x15e2637c0c71721 0x159c1144c71874a) (w 0x31d6225853698e7 0x1e741888725061d 0x2f7460880e28e4b 0x1c943c74c1185a6))) (q (q (w 0x30446489011822 0x1c9614e8c650582 0xb4c60880ad0621 0x1c943c089d90f36) (w 0x1c9614e88c91202 0xe6e24e839b094d 0x1c8c38b83a7095d 0x30fc1d3871698ef)) (q (w 0x99c18b4c79895e 0x1be43a587270246 0x313c6044c7b8df6 0x215442987ff0f0a) (w 0x24044648893053a 0x1ff46008c0898fb 0x31fe48088c91126 0x272c13182690409)))))) (q (q (q (q (q (w 0xe941eb84730e32 0x12fc26483b3130a 0x30444b180ef0972 0x31fc3b5878f0f76) (w 0xb0c06080c71242 0x224c14e8c651846 0x129a63fc9011192 0x258a567c3a5159e)) (q (w 0x30442648c819856 0x232406080c71242 0x67c63d4c839202 0x67e63b826704d2) (w 0x1c9c4d882250df1 0xc3c10e82670b9e 0x127424f819f0646 0x135c64184a90d16))) (q (q (w 0x24044648893053a 0x27d40cf4c858c1a 0x1a2c24e849f1242 0x12fc25484c901b6) (w 0x26a41e38c83096e 0x135c64285d716c6 0x24044648893053a 0x1d043c0879b13b2)) (q (w 0x1e2452b8acf130a 0x67e63f878713f6 0x27c4188811109d1 0x1e6c0cf82410642) (w 0x225414e8c7f0f02 0x1414285850d1206 0x6d463e86c50d86 0x27d62ae89b0833f)))) (q (q (q (w 0x83210fc21f0629 0x24e218ac093012e 0x12aa0cfc693033e 0x1f745674c7d874a) (w 0xf3c6314c7f8ffe 0x10542ea4c8383da 0x188400881a51362 0x320c642c9a903e6)) (q (w 0x31fc42a86c305b6 0x12e450684c9130a 0xd541ab80ef097e 0x31fe48188950a0a) (w 0x2a52565c4c91595 0x2b2c25d89a90766 0x2b3c4c24c878992 0x1f743ff80ef190e))) (q (q (w 0x14946314c87969a 0x321464181ed097e 0xd541ab860d05b6 0x240c44a80ef190e) (w 0x6d463f86c510aa 0xb7c17289631242 0x67e0cf82dd0d26 0x24e20f6c0ef1595)) (q (w 0xc420cfc693033e 0x20b45944c7f8246 0x2ffc0cf8c529653 0xd5400881f2833f) (w 0x12ec16d85250b12 0x7ce1ab80ef0972 0x2f6c0e6850b18f5 0x290416886c50d86))))) (q (q (q (q (w 0x30f2629c9d90f36 0x259462987fb0f02 0x127c26586a903e6 0x233414e868b093a) (w 0xc144838897120a 0x135c49d89bd0646 0x132c0f986a8987b 0x36c5314c53860a)) (q (w 0x214c16986c514c7 0x25946048c7b8f1e 0xa7461e84cb18a6 0x241c44b8905119a) (w 0x2592604c93b137a 0x241c2658c5318f6 0x30f64de829d0f06 0x6d461e8c091751))) (q (q (w 0x3bc4b24c099276 0x141426584b918f6 0x1e043c18a410d8a 0x25944838c52987b) (w 0x24ec60489bd05be 0x32160d2823c9813 0x1c9c37c839b0e2d 0x2a2c4c34c878e46)) (q (w 0x26e410185970082 0x187c13182691356 0x142c3068c770c56 0x295c36286c30a1a) (w 0x1e043c4876f1482 0x233414e82c30f0e 0x31c1728897120a 0x80e0da83210646)))) (q (q (q (w 0x295c3c389fb159d 0x2b40724c898f12 0x48c24f8c4481cb 0x12e2645c16102fa) (w 0x3f44c380db098e 0x272c3a38c8b15ae 0x58413385050a16 0xc4418786c50d86)) (q (w 0x29043cd8905119a 0xb043c487410f02 0xb9426b89bd0406 0x1bd2101c0c7053a) (w 0x2c1c645c49d093e 0x248c0da8202991b 0x67c49d89c11812 0x18444cd419f97fe))) (q (q (w 0x1a4c4cf4203933a 0x28720cfc19f1342 0xf1c2ca4a1d8ac2 0x30261e384be97ff) (w 0x1bd2647c5991515 0x31405e87170736 0x32461d283da8737 0x2532649c1d5127d)) (q (w 0x316264ac94b0c22 0x142c63a419f833e 0x235444f8c8718b3 0x325e3c2883a98eb) (w 0x277264ccb77108e 0x1aa264dc5f10bde 0x156c5a54c9d8b46 0x3286500874c993f))))))) (q (q (q (q (q (q (w 0x12a2651cc531231 0x322a652c49f0182 0x32416284a90356 0x1d1c6528ca78246) (w 0x29b446489011396 0x1e143ee829d064a 0x48a654cb77108e 0xa7463282c10182)) (q (w 0x24e426b8ca89957 0x1be2654c50b0a1a 0x12e42b380ef1156 0x1ddc265822918f6) (w 0x31c3a4874b18ea 0x308c1608cab0356 0x135c14e8ba918ca 0x141436182670f0a))) (q (q (w 0x1f7465286c50a1a 0x1dde2658c2a8e93 0x1c744e5874b194d 0x329e06482c498eb) (w 0x1c743a58123036a 0x135c3bb88ab11c2 0x227c63a4cad994a 0xb7c1728cad11aa)) (q (w 0x1e1426b829d0e92 0x143428286c304ce 0x1f7465286c50a16 0x12a40ca8c8a8e93) (w 0x1d2c09180c9058a 0x2364451871d1396 0x135c5368ca50e92 0x211c3c287dd14d6)))) (q (q (q (w 0x99c188884b0fee 0xc9414e879b061e 0x1b14285850d0d86 0x32a45bb88411482) (w 0xc3c36186c504ce 0x21043cd8a410622 0x1d2614e832516ee 0x1e143cd8cab0621)) (q (w 0x29b614e88471082 0x2dda51bca370f01 0xc9438e874b14da 0x31d65358b7694db) (w 0x29b453d8cab90a6 0x32b606082c494db 0x8a402b81b10246 0xc44187819d0b7e))) (q (q (w 0x21043c2874f0f36 0x256a0cec29d108e 0x16fe16f82e51946 0x23c445c84d714da) (w 0x29b64cf893111e6 0xc3c651cc970f3d 0x32be14e832504ce 0x32bc655ccab0d85)) (q (w 0x24c44798a6d0b7e 0x328c1884a6d933e 0x328e14e832502c2 0x328c3628c9710a9) (w 0x24c44cf8a6d0b7e 0x16fe0cf874911e6 0x259c4df8c531249 0x24f464c82df05ca))))) (q (q (q (q (w 0x16fe0cf85bf1216 0x3fa3a4c74b0245 0x42a536c7890e82 0x10442494c9781de) (w 0x32be31089a89947 0x31ea658c2950d11 0x444174cb38996 0x14941aa8bb2996b)) (q (w 0x443f24bb38a52 0x57c0568122996f 0x57e56a86c4815b 0x32e65bb88411482) (w 0x2ddc540ca810d89 0x67a65ec5071977 0x32f44974cbf9932 0x67c65f8cc19262))) (q (q (w 0x14143bb4cbf8b7e 0x14dc21387c69987 0x32ea3e3c4a70a76 0x264c48b8cc59986) (w 0x2462663ccbd12b2 0x331c4ad899f198a 0x16fc0cf82df05ca 0x16fc0cf8cc1197e)) (q (w 0x1f1c2b486f0997f 0x14dc0bf84450ea2 0x47c08e83890a76 0x330c26d84dd0236) (w 0x1d3c4b389bf124a 0x326424d82df05ca 0x234444d89a3053a 0x1d7442387dd132e)))) (q (q (q (w 0x2ddc42587f71082 0x67c2df8cbf127a 0x272c2f787188ad3 0x6b458c84a68b7f) (w 0x1f1e56783a50bde 0x19fc55c8a8b1945 0x314c4874ca38b9a 0x6b42bb4cbf91be)) (q (w 0xe9c05e839b143a 0x272c38c872318ee 0xf1c5108948817b 0x2b3c4a184c7096e) (w 0x3f21cdc1b30be2 0x3140be814501ca 0x1f1c4a140e58652 0x25343fe8a490b46))) (q (q (w 0x1aa4151877118f6 0x249c62984cb127e 0x237445388df10e2 0x1ac419483270d5a) (w 0x328a07ec90f060a 0x25244a5894d0b2e 0x183431586270c3e 0x250c2638c9c828b)) (q (w 0x21c43b887c7129a 0x1f74651c8dd114e 0x51436188550ffe 0xbc42f787191396) (w 0xc9c46e88a710e2 0x1ab42eb86b10652 0x33064a3850b0a1a 0x229c43881450b7d)))))) (q (q (q (q (q (w 0x142c28685d711ba 0x7446434145928e 0xb4c5fd80dd039a 0x1b0c42a87dd0f22) (w 0x330449f82a3028a 0x229c438850d0a16 0xca419386ad11ba 0x249c4a780fd0d62)) (q (w 0x443f745bf928e 0x331646f800f0026 0x110c3b887c708f9 0x229c1aa8357198a) (w 0x14dc21487190fa6 0x12a23e3c87111ba 0x2fec07d81cd187e 0x1f1c49f82a305a6))) (q (q (w 0x14ec29b84290e2e 0x1ffc3ee87910fee 0x16fc362885510b2 0x1ab4193832901fa) (w 0x237445388710d62 0x3ee4a38927129e 0x132c49f82a318f5 0xd5c66240fd8eee)) (q (w 0x25244a685971572 0x10a612e862b0c3e 0x23744538871017a 0x251c2868927028a) (w 0x1ce41cd80e5017b 0x249c16684290e4e 0x143428288dd114e 0xe5c25340e5928e)))) (q (q (q (w 0x1c9c64586f91286 0x3740e684c71396 0xb4c5fd8c7b17ba 0x243c072893f0546) (w 0x29ec282850d01fa 0x1e4452086c30d8a 0x29ac3ff87dd0e7e 0x3ec4238841109a)) (q (w 0x229c4388927129e 0x124a072c94711ba 0x330c36240fb885a 0x2f7665f894e8b7f) (w 0x1ab419383290289 0x2b3c4a141458d62 0x7f40ea89490b3a 0x1ffc3ee879105ae))) (q (q (w 0x1aa406d8145108e 0x1b1428284cb0972 0x243c4a782dd0d86 0x249c5ee893f0546) (w 0xca4651414581ca 0x29ac35886ad064e 0x215442987ff0fba 0x39416e8927028a)) (q (w 0x33043624145929e 0x514171893f129e 0x15ca0fec92701ca 0xe940d6847d0bca) (w 0x12bc2a0868b1916 0x164062817d0952 0x272c39180bd0fa2 0x141428684290736))))) (q (q (q (q (w 0x1fdc62c86c30d8a 0x211c42587ff0fba 0x2374453887103fa 0x514171893f128e) (w 0x1664a7892701ca 0x330419383290f8d 0x29ac3fb86b10d5a 0x214c42c87ff0fba)) (q (w 0xb8c49f805910aa 0x249c072894f028a 0x141c3624059928e 0x3164a28947017b) (w 0x16f420284450a6d 0x1743a787cf0712 0x9342128329061a 0x1ab435884dd09b6))) (q (q (w 0x216453587a30fee 0x126c062885510a6 0x251c02c89450a0e 0x1aba02cc8dd10e2) (w 0x39619380c58be2 0x20e20a2c2a305a5 0x1644a941fd8be2 0x2d1a02cc569033e)) (q (w 0x1d44614419f8c52 0x11e437289b68713 0x11e439183888737 0x261437289b70c3e) (w 0x12e426489bd1192 0x142c286850501de 0x10a649087f50713 0xe4422f85cf0835)))) (q (q (q (w 0x13bc25f86b709ee 0x87408880ef09d2 0xc3c18889bd1242 0xa743cf84290646) (w 0xc42214c60d0a0a 0xe8409187190642 0x11e44e583d70e8e 0x1b943ce89b70c3e)) (q (w 0x135c14e83890fe6 0x32943de850b0a1a 0x232444989bd0fba 0x13244c284bf0766) (w 0x248428280ef0972 0xe6c1ee43898852 0x32463282c50402 0xecc4c283890646))) (q (q (w 0x3bc25c84bf0992 0x1e143de89bd1242 0x2404282829d0852 0xe2602c86c30403) (w 0x1b121cdc21d0b9d 0x87a1c4c9390712 0x31142748c8b0222 0x90419081b113e2)) (q (w 0x1cfc3fa41b1853a 0x25404985410206 0x295c63b421f8132 0xa740da82c30f12) (w 0xb94063821f1126 0xe6c18744299192 0x10a409b832313ae 0x183414e86111362))))))))) (q (q (q (q (q (q (q (q (w 0x143428589cb0362 0x225448188c90f3e 0xb94063821f1126 0x6ac64341b18a0a) (w 0x32946118c650586 0x187c0d887dd0f0a 0x224c46486e5136e 0x31c10f86c3137a)) (q (w 0xb94285850d053a 0xa741918b0e8363 0x1b140d88938843f 0x30421c4c0590712) (w 0x1fd43ee8791194a 0x2c743a8817f0a82 0x26dc30f839b8e46 0x1c9419183210dca))) (q (q (w 0x23244b182df0d86 0x135c14e89bd1126 0x6c4480850b0a1a 0x1641c488d31272) (w 0x1fb4289415f82be 0x57c4cf41b18e3a 0xbc60b88b282bf 0x30cc1ef4321806a)) (q (w 0x8221c4c04107ba 0xbc0198429836a 0x5be0b784ec8a27 0x13722b4c04107b5) (w 0xb4c4b145bd8236 0x310426d46b781b6 0x7b435b472589ba 0x1e1460146b79596)))) (q (q (q (w 0xa7435b475190aa 0x1ade49088550f22 0x1fdc35b8b591309 0x26dc14e875110b2) (w 0x15fa35bc9390dca 0x26a4077855b147e 0x1d4449087c785de 0x26a45a8861712c6)) (q (w 0x21545a6829d0d6e 0x1ade49c86e5136e 0x7340e88ca5190d 0x1e443ee829d05a2) (w 0x14343c28c651846 0xd5464147ed8a16 0x225425f835705b6 0x20e607782ef1206))) (q (q (w 0x1fb44b182010f8e 0x24044648893169a 0x1adc3a889210a0a 0xa7449c89bd10aa) (w 0x1eb235bc05902be 0x264c24d8c510e4a 0xa7463286b715aa 0x214c3d188550f0a)) (q (w 0x224c49c88590fee 0x1ade0af89011192 0x1c964818bb31071 0x310c3d648399242) (w 0xa7441c89930936 0x21643fb88530f46 0x1f1a41cc8c91126 0x26a430b8855169a))))) (q (q (q (q (w 0x20e641c8921136e 0x2b5410087250f8d 0x258c49086e51072 0x26f435b82df05ca) (w 0x21545a680591272 0x32a20afc99f02be 0xc3c36186c504ce 0x21043cd8a410622)) (q (w 0xc9414e8cb916ee 0x139a0afc15f133e 0x117c20d416f82de 0xe341f083aa8403) (w 0x1ade3d883ba8757 0x274a392c459092d 0xa7459f47c7898e 0x2d9a41cc0c705ca))) (q (q (w 0xeea56ac0ef0996 0xb7c1694b0f8f66 0x16745454b3f81b6 0x1eec3c1883896cf) (w 0x2d9c4c384790712 0x185c38089ab0f6e 0x2334361860d0c3e 0x143437589b9120a)) (q (w 0x31941cd4bb38a16 0x1b0c61e861f1846 0x248c661896505be 0x1b14286850b1766) (w 0x225c48288cd053a 0x20e21cdc6eb1372 0x261a41cc8550f0a 0x2cfc4b24bb396b2)))) (q (q (q (w 0x2cfe14e81ed1596 0x25945c483b31385 0x134c59f89ab16a2 0x20e44918bb30f22) (w 0x20e642c87f710aa 0xecc1e38a971355 0x1bac4dc84c7096e 0xe846258b06967f)) (q (w 0x31c10f8c610586 0x1fb25a8c29d05ca 0x248c661896505be 0x2cfc4c3847916a2) (w 0x1ef45a688390a0a 0xe6c42a87dd0f0a 0x26e444b8905119a 0x57c02c86e10dd6))) (q (q (w 0xe6c370893a8737 0x297a1cdc15f00b2 0x26458e47ed864a 0x2ddc5b485369073) (w 0x8401182c4963b 0xa0c2f68660967f 0xedc4068aa896a3 0xb9464c480d8c52)) (q (w 0x22f45b388b29713 0x2a6e54d82c09767 0x2f764b08777123d 0x305e46a877711c1) (w 0x2c0a614c7771155 0x6ac6534c3385ca 0x67424f8c8b0246 0x1c744e587790e96)))))) (q (q (q (q (q (w 0x211c3c28b3f00fa 0x1e6c18782670622 0x30a20cec29d1082 0xc4019889f05ae) (w 0x132c16f8c7a9853 0x30a40ce88d5182e 0x29ac3c88a410d86 0x142c5bb88471082)) (q (w 0x2e2465d85050a1a 0x57c65e8325053a 0x210c4294b898736 0x48a60bc3251087) (w 0x10c42818137194a 0x24bc08884e909de 0x99c28289cb0e8e 0x1b1453d86c302c2))) (q (q (w 0x290465e8311061e 0x211c42087dd0f36 0x2e2446c88a316ee 0xa741cd86ab064a) (w 0x6d46568a1c8737 0x1b12614c74f1713 0x126c61448439086 0xc440b089cb033a)) (q (w 0x211c42087850f36 0x29ec361861f0fda 0xa744ce8c170d8a 0x24c447888831172) (w 0x57c37089a1064a 0x57c375839b00b2 0x294071415f80b2 0x67624d84a6814b)))) (q (q (q (w 0xe6e23b842b0cbd 0x2704370815f137d 0x26ea441c15f00b2 0x24f44df88610dd6) (w 0x30f65b4853c9853 0xa0c3068801040d 0x1674022871b16a2 0x3044c487110df2)) (q (w 0xe941d38b890192 0xb144d6855f0ac2 0x20a45b18c5b0ae6 0x21243ff876d0f0a) (w 0x6d42f286af108e 0x30a417286eb1376 0x24f44418325137e 0x57c44d88d11212))) (q (q (w 0x2512400c059053a 0x73c2bf48838a0e 0x7545fd4b518aca 0x3106400894e9853) (w 0x1b0c42a8b4d152d 0x2e0e5c186c29887 0x1644a886e11881 0x2da43564c459002)) (q (w 0x17b43574b698a6e 0x1c5a628c3271897 0x29f63fa8a7d184a 0x254c6228ab11299) (w 0x185c6214c779002 0x12dc1d983c71292 0xca43584ca3898e 0x1c5c2f586ac9953))))) (q (q (q (q (w 0x2e0a628cc511952 0x19a2140c61f0502 0x1fbc0ff82370c0a 0x3b407482d7198a) (w 0xa8c1e683cf01b6 0x132c49f84b70972 0xe2448785bf01fa 0x184430b894b1292)) (q (w 0x20a452086c30c1a 0x210453587910f7a 0x31443db88471092 0x11e414087230e02) (w 0x14342858ca31286 0x249c4a68c770a0a 0x23744538871128e 0x3104622880112a6))) (q (q (w 0x16602c8c410dd6 0x274a07ec6e71379 0xe2628281ff8982 0x2d2207ec0fd00b1) (w 0x16fe0c682ef098a 0x181620a84110929 0xa7417287510d89 0xe9c2f38c5a8ea3)) (q (w 0xb0c4f287169693 0x279614e8c2318ca 0x2e0e14e8323194d 0x13f4334846d0ab1) (w 0x310612082830bd2 0x77c03d847b0501 0x304574827f040e 0x1d9c3e986f1008a)))) (q (q (q (w 0x310438c87170e22 0x2d244f282df1706 0x6d42af855b0ac2 0x2254449829d0a66) (w 0x63448088c91206 0x14542a9407b9242 0x1ec3a741df89e6 0x20a40ef89930936)) (q (w 0x215c3ff876d0f0a 0x63426786c510aa 0xa7402c87511242 0x3f44db89bd07a6) (w 0x11ee2b187ac80f7 0x61c09980b71505 0x2b8c27981df09d2 0x156c6508a968e23))) (q (q (w 0x12dc1d983c71352 0x130438889930936 0x1ec28289b7137a 0x3f414e80590616) (w 0x157c2b089e480f7 0x24842df89628ea3 0x288a574c2e505be 0x1ffc3c28b490ea2)) (q (w 0x232444988d310aa 0x2ba44c281b51202 0xc523a8c059009e 0xe9458a4315836a) (w 0x310630f86c291a7 0x199e04c80970ccd 0x1af2302c60509cd 0x10440c58a5b13ae))))))) (q (q (q (q (q (q (w 0x13cc30284e70aaa 0x31164fd874c8c0b 0x1c640608b49143a 0xa746118c650586) (w 0x19741024c51836a 0x1e1c4fd876f18b6 0x163c0e589cb18a2 0x115430b861f1352)) (q (w 0x240446488930c1a 0x11b42ab465d836a 0x2484140818d098a 0xb0c62880c71396) (w 0x24044648893053a 0x2bac3c04281836a 0x1974287828118a3 0x18144c985110936))) (q (q (w 0xe9448188950a0a 0x2bac3fd4281930a 0x26c4308855d1446 0x2ba42d981b50502) (w 0x13c02c8751130a 0x1ec07e89b7137a 0x2c545538b3a80f7 0x148428e8c6281fb)) (q (w 0x1ee03d89388503 0x12aa302c6931371 0xb945ae465d949e 0x2ba60da8b808ea3) (w 0x27942ce82dd0d51 0x156c2af85611356 0x6d444b8905119a 0x248c0f989649703)))) (q (q (q (w 0xb7417282df0d52 0x126c25289950586 0x6d448387ad0aea 0x248c2df896483e7) (w 0x279402782e505be 0x7cc2af85611702 0x214c3ff87851692 0x1bb414e86c510aa)) (q (w 0x6d444b8905119a 0x16434984c30c0a 0x116c24a41f380f6 0x31f2252c5530ab2) (w 0x1ffc57449e5818e 0xf9422c84949703 0x154c2ab86a9086e 0x31de376818d060a))) (q (q (w 0xf1c4c380411921 0x1efc5008a971356 0xb9406382c30f0e 0x12dc1d98c771246) (w 0x1a4c4dc84c3036a 0x125263ec505053a 0x31f40f94ca388ae 0x1d5a0f9c07b00b2)) (q (w 0x1a4c49d4c7d94ae 0x30e203dc07b03e6 0x1d6c42641f385de 0x21043ae84da9873) (w 0x1e2c4268a5e994f 0xc9442189b694bf 0x1314490484380f6 0x32e62dd86c2995b))))) (q (q (q (q (w 0xc2c44c4cbf861e 0x32044904899936e 0x141444c82e505be 0x1e146198cac9133) (w 0xc9414e8b77108e 0x1ec02c88431132 0x28d453688689087 0x7e010801f0e12)) (q (w 0x1c263cf8855197d 0x1f437c877918e5 0x3040b082670e4e 0xc443618a7b0356) (w 0x28ac1608c23061e 0x21043c2879b1482 0xc9414e8b77108e 0x247c63b84b68357))) (q (q (w 0x231428281ab05ca 0x6aa133c8fd111e 0x99c268891f05ca 0x32ec462888f11fa) (w 0x2ecc5c489ca8357 0x29ec1d281610c1a 0x15cc1888c410d86 0x1e6c5208a210af2)) (q (w 0x211c42087ff0f0a 0xa740da85e50d5e 0x297c59f4267864a 0x17945de86689133) (w 0x22641338099012e 0x32ec0d58325053a 0x6ae03d80591086 0x99e0ca82450451)))) (q (q (q (w 0x48c24d8a1d0e9d 0x99c1628b830182 0x1f44e5874b0ef2 0xc3c18881610e3a) (w 0x211c42087850f36 0x1b0c53d86110fda 0xa7460b86c51882 0x228c43688d9064a)) (q (w 0x1ee03d81ab126e 0x1372388c5150e21 0x123c2ac48438936 0x24c1ef88e890db) (w 0x122456648998132 0x297e317858e946b 0xe2536c18d021d 0x279a566c0110026))) (q (q (w 0xbd410b49e78ac6 0x5ac07b4b3f83ce 0xb0452784a89713 0x17945d04a4f864a) (w 0x185c38686c29743 0x158414f87ac8e1b 0x31619580c49767 0x1d3a4edc1af13b5)) (q (w 0x1ba5dec561053e 0x13a427781550862 0x440078830982f 0x31142b8483191e6) (w 0x15746228ae891e7 0x31ce3fe8824988b 0x6661328199044d 0x1fec63bc9d905a1)))))) (q (q (q (q (q (w 0x320614d8b6303aa 0x15c2656c7ad0f1d 0xfda65dc8470ffe 0x29342554cbf8922) (w 0x330624d8b06949b 0xf72661c5a307f1 0x6dc5984807900e 0x61407581069663)) (q (w 0x2102075c029004e 0x179400d4cc7905a 0xe9c1cf89dc9993 0x1f9464f887e9997) (w 0x165c2d285a30fce 0x3336006800b0012 0x19c1fa872507f1 0x1f9a016c02d004e))) (q (q (w 0x333e2cf87258e1a 0x2222668c4d114d9 0x333c03d4cd38b3a 0x214642882c0999f) (w 0x33562af856113b9 0x325a392c7250035 0x24264bc029004e 0x335e297852d06b6)) (q (w 0x16943f38b410fc9 0x3400580090b2e 0xb0c345865c9683 0x19760da83a51446) (w 0x32260da8c890585 0x33662af85610de1 0x745a48cd51445 0x2d260da886510be)))) (q (q (q (w 0x175c13f846d16f9 0x15c410583df0afe 0x1ff43b787bf1402 0x7545fd878f0f26) (w 0x1d7c0dc420b8ab6 0xa5c10d476f987e 0x148e29186d096fb 0x2df6013802b16f9)) (q (w 0xb0c66dc56f095d 0x1eb42b584a699bb 0x18bc6474cdf9492 0x29ac66f86ac99c3) (w 0x339611c85ce99c7 0x154c2aa84cf1945 0x132425c4ca3831a 0x183c2b18a6499cf))) (q (q (w 0x13bc24d87aa99d3 0x33ae006800b0012 0x21fc13f83d50cc5 0x15f410b85a90422) (w 0x21bc41388090606 0x33a43a787ad11e6 0x17642b180270056 0xf561a9887b0546)) (q (w 0xf5467583530265 0x183443b8065112a 0x18f400d846308d2 0x7dc00680090fce) (w 0x191c446800b0c96 0x1b6441743d58122 0xf561ad83d499d7 0xf52527c0c7149d))))) (q (q (q (q (w 0x1e9c19743d586ba 0x33ac36647a78dfe 0x33ae0058009001a 0x33aa527c49b149d) (w 0x1e5416a43d587aa 0xe0e1c1840299d7 0x20ba1eaccd707a9 0x3400580090d2a)) (q (w 0x44428184e899af 0x1e6c36283110a0a 0x19403388411482 0xc943558b770546) (w 0x2c4428cbd0f56 0x335c3f78009001a 0x21dc006800b0012 0x19e1ea889d10f6))) (q (q (w 0xb844358cd11129 0x33b6014802705ba 0xa6014802714d9 0x2c0048ccf0035) (w 0x3334156889d001a 0x242536c3250d52 0x2ae42c785210c76 0x72c0ea88890972)) (q (w 0x276416982d101b6 0xa8c351883b0f02 0x2418187e519da 0x1f940d5800d0016) (w 0x2c0048a6d0606 0xab444e82a3001a 0x20bc26186ed19da 0x1a8e006800b0012)))) (q (q (q (w 0x19c3518cd710e5 0x19e43d83d510ee 0x20ca014c3050051 0x3403386a38d26) (w 0x2441780090016 0xb4a033c00d0016 0xcac625487381be 0x486053812094db)) (q (w 0x1b12625c5ef0d59 0x1c8a0b1c2d302c6 0x7c42ca4ccd8c4a 0x18bc0f8858e999f) (w 0x31dc3c04cd78472 0xa6c0da81d50586 0x2df263bc0c705c2 0x21bc1818ced8b4a))) (q (q (w 0x31de386889118ee 0x33be3c288470d59 0x211c3ee8c790951 0x33bc16181af0d5a) (w 0x1794428832d0656 0xc0c2cf8b7d0036 0x34005801d0012 0xb8414d886510be)) (q (w 0x33bc1614b7d818e 0xa6c17080c7036a 0x18bc66b85ce98f3 0x17942ef88911042) (w 0x1fe42ce8c790bae 0x22245be87e50cba 0x227417080c718ee 0x1a543f7829b07aa)))))))) (q (q (q (q (q (q (q (w 0x240068067112a 0x3272033c8770016 0x1c3466948918dd6 0xa4448801b005a) (w 0x34005800909a6 0x30464d402d860a 0x316c2b0855f0192 0xb7c0da8a230cba)) (q (w 0xa6c432885f003a 0x1344014401d874a 0x217e34589c88053 0x33b400d85e50ae2) (w 0x21fc1d2801d10de 0x19c4358305005a 0x1fbc1ea889d10ee 0x2400688950d2a))) (q (q (w 0x1dc400d401d8016 0x2c004830319da 0x32cc435402d801a 0xb7c0da82c3018e) (w 0x1e2c424802d0fca 0x7440289fb0ffa 0xf5444e88770536 0x3444a86950fde)) (q (w 0x322200ec00b0012 0x74351402d818e 0x340058009112a 0x1b1453d81b0803b) (w 0x6c611f831c80cf 0x15f21eac2390ba9 0x12d41f8486588a6 0x1c86060872090ef)))) (q (q (q (w 0x12a25bec1e50b25 0x111c23f4c778936 0xa9c24f87ac98f3 0x5760ae86c49913) (w 0x326e27384690b99 0x22340f386210fcd 0x1eac0778a6f05b6 0x24436286c30a0e)) (q (w 0xd341aa889d0266 0x34005800906b2 0x19600e80eb00ca 0xac048c59f167d) (w 0x1a8a013c01d004e 0x18cc2e6402b9726 0x2ddc41940eb882a 0x741a6887b0d26))) (q (q (w 0x3444a86950fde 0x2272351c00b0012 0xd6400e47ab86b2 0x1fbc0328800911b) (w 0x22140058009001a 0x19600e834d10f6 0x200600e84cb192d 0x1f9c00d8c4d1139)) (q (w 0x21bc0138ced111a 0x210452087eb05ca 0x1a8c44a86950fde 0x2c004800d05ba) (w 0x741ac806490df 0x21bc01482dd0d2a 0x1a8c4208a41112a 0x1961da83da8053))))) (q (q (q (q (w 0xe661cc855f0ae9 0x814236827f0d05 0x163c1d981cb07ae 0x2224410862f18ae) (w 0x15d451c85d70aba 0x34005800918b6 0x188436146a3836a 0x20cc38687aa90df)) (q (w 0x33b43f3801b0d26 0x340058009004e 0x1a2c5cf47ab803a 0x1f940da801b1392) (w 0x20cc34a87ef0f56 0x24005800d0d26 0x1f7c4fd86a290f7 0x338c253876b0f76))) (q (q (w 0xe94014868b0d1a 0xb4400886a8d47 0x3434a87ef0d1e 0x1c1a435c00b0012) (w 0x6d4014886b0d46 0x1a543f787ab0fca 0x2c00686931066 0x225443d83a50012)) (q (w 0x1a3451146a390fe 0x12ba32ec1b50cba 0x295c40087eb018e 0x3434a87ef1006) (w 0xac1d2800b0012 0x9c67687e70036 0xae0058009001a 0x32406085e91691)))) (q (q (q (w 0x2d0432e8c5b0036 0xe94006800b0012 0xac3f2886b15ee 0x3434a87ef074a) (w 0x21fc014800b0012 0x2c004882f0d46 0x4cc274402b801a 0x20cc349882e8d47)) (q (w 0x1eae006800b0012 0x2254400c4c71121 0xd343e6402b8056 0x225434a87ef10c2) (w 0x243f2802b0036 0xa400e800d0016 0x1c3400d40298f56 0x9c67687248057))) (q (q (w 0x20bc006800b0012 0x3400580090052 0x223444e40278f56 0x30c1634027804e) (w 0xbc44174029865a 0x74006800b0012 0xa745d64009804e 0x3602080648017)) (q (w 0x12fa00ec7fd1445 0x14a425c402787a2 0xe9452a865c80cb 0x1c9633785548187) (w 0xf6a3d5c62f0b99 0xf6e0208c6118f2 0x1aa2435c64519c9 0x1334448487b8b4a)))))) (q (q (q (q (q (w 0x221606380c290ff 0x22260d7829f0585 0xa7441a83630f99 0x6b44ee488d8536) (w 0xe7c4ed48958366 0x19042ca489d874e 0x63e0a7818e93b7 0x320259fc2510479)) (q (w 0x244eb4b4185be 0x27be00489ee93af 0x27c2037c00900dd 0x2452d49f18012) (w 0x29fe0048a7e94b7 0x2f8256fc00915bd 0x2427e4b498012 0x20fe004883e89fb))) (q (q (w 0x22fa01ec0090079 0x2401d48bf8012 0x22600480888077 0x21201cc0090071) (w 0x2446540858012 0x21e00480869197 0x318a467c009119d 0x246414b9f8012)) (q (w 0x2b360048acc97c3 0x305a140c0090501 0x183c4a540098012 0x4c00787ea982f) (w 0xb42631c8d70022 0x156263cc6c31566 0x1a22640c4910dde 0x20d2641c6e5052e)))) (q (q (q (w 0x238c008800f0026 0x11bc0a089e8992f 0x11be61285370a76 0x163a64ec5ef0745) (w 0x334e2cd8cb383ca 0x1ba61ac4a11869 0x216266bc43f02aa 0x205c5994ce58eb2)) (q (w 0x2cce2ae874f0fd2 0x1ba4f5c25713d5 0x174a19dc3390676 0x17642e04ced8476) (w 0x33c61a489d699df 0xb0a679c2970d01 0x86267ac5750d1a 0x75446d83030b4a))) (q (q (w 0x33de04f809b0396 0x33e614e82e51759 0x2dd267dc2df1759 0x28404f85d70bbe) (w 0x197c639857096eb 0x2dea639c479074a 0x2eee5dd882514d6 0x2bfa67ec13109d9)) (q (w 0x1f4c23e4cff8bca 0x340e2ef85729a03 0x14ea682c1310639 0x6d46624d0782f6) (w 0x163410785b29a13 0x2904564420f8b2a 0x342e0638b2c9593 0x197a686c41709cd))))) (q (q (q (q (w 0x1b0a224c44908aa 0x2cc06b4d0f8c56 0x26c02f810f021a 0xe84253405f813a) (w 0x344e1c883d09a23 0x86c10c81a1038d 0x86c0d082189a2b 0x23ea68bc09f0136)) (q (w 0x1b7e30b88ff0dbe 0x70a47dc5e90e2d 0x165c5c34d198342 0x69a5c3c5e511fe) (w 0x2c044754d1b8392 0x1a1434385d70b46 0x1b7c47f89070dd6 0x28404f860d0c2e))) (q (q (w 0xc7c57746df8ab6 0x27604f809d06fa 0x33dc5ae8a27177d 0x236c46b829b036a) (w 0xc0c1828cc511c6 0x27416e82fd05e2 0x20c38688ff0dd6 0x27636f808100fe)) (q (w 0x27604e8693120d 0x129a36fcb5f11d5 0x1b7c1d28a2797b2 0x1ab442387ff0fba) (w 0x23dc3498907170e 0x1da416a409d813a 0x27604e89028dbf 0x240a3b4cb5f1205)))) (q (q (q (w 0xb8446f8b5f8d2a 0x2f6614e802c970f 0x197c41387ff1619 0x2c3623c855d0bb2) (w 0x33de2b081930ae5 0x7743b2877b0509 0x40606f81008ecb 0x237e5ec869511bd)) (q (w 0x345c10d8695038d 0x26c030859f0606 0x237c4734061813e 0xd644718b8706a6) (w 0x18446d809d1216 0xe9467f40619206 0xb5614d82d491bf 0x186030876911d5))) (q (q (w 0x289a3b4c019075d 0x342446d48e38bca 0x1fc04185a90d2a 0xfe448188e78102) (w 0xe5453c80a10136 0x156c58088eb0ae2 0x241c03088f70bca 0x2d8c46d4b8796ae)) (q (w 0x1a944738cc50436 0x23ac5c389030d2a 0x20403f80831602 0x17942ad809f0136) (w 0x18447b8a790352 0x18a03fcb57120e 0x28404f86870c62 0x2c22031c09d1216))))))) (q (q (q (q (q (q (w 0x1b545ba80630b46 0x27448589071206 0x23fc03088f70ab6 0x240a030cb5700fe) (w 0x18e04e890b0db2 0x23fa03fc5e51681 0x27448585e516ea 0x20457e80608103)) (q (w 0x1860318b57120e 0x289a031c01501ad 0x173a040ca490ffa 0xee42be40838476) (w 0x2a141f8409b8df2 0x27e0d181c2813b 0x6d462d8a431751 0x132c48140a185be))) (q (q (w 0x17a1dcc06111ae 0x2d7c03088d7060a 0x2c0202fc9030772 0x33ac40840618ab6) (w 0xc9435743b98536 0x236e2858aa891af 0x239e06382e10581 0x14da428c32510a1)) (q (w 0x1d0c3f148eb8a0e 0x23fe0088b9e91ef 0x258a481c05f143d 0x20fa483c9650d26) (w 0x17c00780130022 0x255a50fcad11217 0x4c3f34a859392 0x2b4602f8011001e)))) (q (q (q (w 0x2cfa580c0b71711 0x117c68941a38346 0x2cfe1398c849613 0x2c9a5abc63b19a5) (w 0x11a44634b278ac6 0x2d7e2ae8cee918f 0x2dfa5bac8871861 0xa745274b7f812a)) (q (w 0x2e1e0198c26949f 0x1ea0afc6bf02bd 0x8c44e407b855a 0x22560118894913b) (w 0x19420d5c6bf0355 0x2cc2327c64f011e 0x16d445646518bc6 0x57e156815e915b))) (q (q (w 0xb203dc6bf00f5 0x7e40d5402d85ca 0x2cc61518c788357 0x12e247fc05f11fd) (w 0x9ec47f4b8981ea 0x2ea60248218973f 0xb6a5ecc0490435 0x3c45f8acd0d4a)) (q (w 0xda448180110026 0x2832613c05f06d6 0x1b3425b8c3182e2 0x17c261851f0972) (w 0x10d41d74c798dae 0x20ca642c3f507ee 0x17c0088013001e 0x334e0c685569067))))) (q (q (q (q (w 0x14b4675c3c3096d 0x194e13e865299df 0x126c1b28b3312ed 0x149c0ba89951066) (w 0x33bc32986cd0a0a 0xa6c6398987098e 0x1a544a88359120e 0x156c48288cd112e)) (q (w 0x26ac3078c791342 0x1a4c4dc89b30bb2 0x2cce5838922920f 0x191c684c35d1065) (w 0x1b32689c6cd04fa 0x34762968d178c8e 0x34741ad86931a11 0x14b44194907920e))) (q (q (w 0x342268fc17506b6 0x347c366827d0c7a 0x2d92483c9070d26 0x10ec2814ca19942) (w 0x2bcc27784e70296 0x115c21684969a3f 0x52c21b85029a43 0x348e69084ef09ce)) (q (w 0x277e24e81af13bd 0x2522483c6d9120d 0x15c260bc94d182e 0x3c5664d258ab6) (w 0x2e3c4bf4d2780be 0x30c43664d29934e 0x2dc0994d2b80be 0x34be2f289729a5b)))) (q (q (q (w 0x12e4698c6d91a55 0x1a42814d33896e 0x139c0a581329a6b 0x22044944d3789de) (w 0x34e60da892a9103 0x24ac4b7807f12a9 0x331c3564d3b92e6 0x131c2938d329a7b)) (q (w 0x34fe34a849b128a 0x24fa6a0c4310835 0x34f26a1c9410546 0x351e4a08d458546) (w 0x1a5431e835d1989 0xe3450d4d4984fa 0xc0c0258cc307ee 0x13344488551060a))) (q (q (w 0x330e02f85a30922 0x21a55dc3051575 0x4ac098806f13d6 0x27ae02f84170822) (w 0x8dc4f5827d0b9d 0x105420b8cc50fde 0x250a6a5c131025e 0x21244fd88d316ce)) (q (w 0x1a543498951160a 0x353e23289029a9b 0x35460ba858f0b1a 0x25442ce88df1285) (w 0x354e34a855d0d26 0x157434988df12a1 0x28c3784d558d2a 0xe4c0dc87ef0ebe)))))) (q (q (q (q (q (w 0x7ec1fd821d034e 0x65c12281cb0766 0x19845088a170352 0x206453c8bbf0afa) (w 0xe7c3ff8b4d1052 0x34f44238849072a 0x250c69f8b0519fe 0x157443888a71aaa)) (q (w 0x16d432d8c170bbe 0x25444a4870d12a6 0x35343afc6950d26 0xca429a87289a9b) (w 0x100c08f80bf0b7a 0x1ebc64586f50486 0x97c41c89cb0ee6 0xe7c0ca824508e2))) (q (q (w 0x1e342b9865f0cc2 0x212c2ef855d19fe 0x1d7441488470ffe 0x206450b8a111082) (w 0x34ca122cb051092 0x237c4a18471898e 0x1a5434989510aba 0x14d43e3864e8a6b)) (q (w 0x25442da88df1286 0x196c34a855d0d26 0x14bc66245359a9a 0x11a434a875f0c9a) (w 0x250a2decd4d0a6a 0x9ec6aa8591078e 0x16f432786551aa6 0x196c6a6853508d2)))) (q (q (q (w 0x2c1229ac5b50d2a 0x254430685bd96d6 0x1ca628286950d26 0x25423afc1ef0b1d) (w 0x141434a86930b7a 0x35362cb8d509a67 0x1ca469986211292 0x1a544a98535129a)) (q (w 0x2abe1d28aae8e53 0x2c9a699c4c3096d 0x250c26384b70766 0x253431d894900c2) (w 0x211c5a687290a6a 0x25442ef89530d5a 0x21ba6a9c6950d26 0x177c35688411482))) (q (q (w 0x1a544a9869312a2 0x14d44a68c8f1292 0x250a6a9cd530d2a 0x211c3ff8d530de6) (w 0x25442ef855d0d5a 0x2e2379c6950d26 0x2bfa6a9c0f1025a 0x355e2ef8d558aba)) (q (w 0x250c1d2869312a2 0x283c5824d598d2a 0x220c27783fb1422 0x188434989510b7a) (w 0x5ac4a989d31292 0x1bcc25b83c3198a 0x356426384b90d2a 0x1ba453048838e52))))) (q (q (w 0x59c4418947141f 0x12e425b83c3198a 0x1a5429a894d098e 0x1bce6ac86f30e52) (w 0x282a394c4c71611 0x14d44a686f31a92 0x351449f45358d2a 0x126c1b28941184e)) (w 0x14b42978945198a 0x25442ef855d0a4e 0x1a5437985350d26 0xa6b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,8191340760960827867280),(5,32644797429122588878479401),(6,99135717566478937183559705),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,229254751658020),(15,684577933243072517),(19,8486502186286791016598),(20,93091900048575592447320089),(21,72542707243241762295095399),(22,328791913211961369),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,145140366901257),(35,145140367032329),(37,92369178460297),(38,109961364504713),(39,13423149193),(44,1144037462735388731),(46,15089778950057228369924),(47,145),(48,68726725337161),(49,98966986522773),(50,120411020058774),(51,945824576950983505908705918982),(55,112161730035856),(61,1080956278068961333),(62,14942214005766452543494),(63,4612194981813821022249),(64,27985281092),(65,1071986469458370723),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,9187518980837935972488),(77,65970200665842499589419577171968573444),(78,7261637491075828389910521844654178),(79,94569476980901),(80,32643506157037429142757417),(82,1252017190694215701),(86,1270064574820999191),(88,127242468005662085500534803),(94,210015244525659),(97,3025594821651047194644),(98,208915598319661),(101,10182836931263069331474),(106,85772108734610),(107,98966516703378),(108,98966516727957),(113,1252017190694215698),(114,208915598368813),(117,1085497268340744399),(123,819742003801809042),(125,1008921229322182856),(126,572019282264440900),(128,84626873656075871471214600),(144,10404224882845128286229),(162,1396148323836420118),(174,210015244001311),(175,1008898684031033397),(177,115463853326510728799469599),(178,123156108107928),(183,120960977551519),(191,1297054836638056472),(192,1297089471455674396),(199,1008927823371681944),(204,1342104577746755623),(206,22817759300),(207,13208440770558865891363),(209,102266259726501),(213,8855247873136459685929),(216,70729097265496320885670042),(220,10773132750418941878306),(225,94569275629730),(226,98967322140834),(227,98967590576290),(228,98967590600869),(238,10847144907794660253730),(239,9445872500154771898528),(246,127007083389081),(248,819750800968704162),(249,972878135564640404),(250,1035927981531660455),(251,1035927981531652258),(254,1603350193733214249),(255,127008694321353),(256,1053954476615459010),(257,8855491120847215517792),(261,42540184180869501483513238020719714312),(263,74962256325246107747139769),(271,11363460092572981239833),(289,1342104578082299938),(290,2535581008154745378435267364438020),(297,130857655943341),(307,1342130966160039973),(320,8302039231554921971856),(322,1369121227842879528),(323,1369155862660497452),(324,1369155862660481064),(332,1080961229026328744),(362,11437233557519181594646),(394,1333096279584350225),(400,1477290636524396551),(413,918838240383246480),(449,12175256455500821782597),(452,127008694149215),(453,126034132625999394608021571),(460,195717969240100),(461,13577312605487772573765),(465,1603340847549096009),(469,128106796474565),(470,13423386818),(471,13691822274),(472,13691846853),(476,13245014476742717653014),(477,1468216364308684866),(478,1468229558850871362),(488,1035941177416278210),(490,1071985917487964335),(493,6815701749346197538292087801585689),(497,122059818082454),(532,10920724722354997215240),(548,1657386792527847503),(549,210015244394575),(567,479133691420857509088199139048465979457540),(568,140204444467401),(573,1878059875398467634),(574,12396716465226540220488),(575,12396716473473078771788),(585,1008921229322191048),(586,1080978823360118984),(587,1080987069898670284),(588,1080987069898670280),(594,633897843965317322347101356192),(638,1139534415615328400),(649,1333096279584350215),(657,1148557009375469775),(666,16710983732),(671,193520556818449),(679,633898146602654643770208157857),(691,231454378844210),(692,12101392913613734617113),(734,572025879535640670),(735,123707340300424),(761,2515296122368746694291070814126084),(769,138554573168874),(770,136905304801392),(807,1144046262788374758),(808,195720250826797),(809,1080995317913796814),(814,13134410574043881480212),(819,202317723713553),(840,237501088940082),(849,67103500542394934978904210),(859,1751943140833026114),(872,1148557009375445199),(879,138665908974841367788668502024),(888,14351864145614343290884),(890,14499438098204019703812),(891,14499451609002901815300),(892,14647012050793696116740),(893,14794586003383372529668),(894,14942159955973048942596),(895,14794631044877875544068),(896,15089787958356128956422),(897,27985420396),(898,197370860912734),(899,53881573244964),(900,126941897023481972852744242),(901,3547433),(902,69827377897575),(904,9445872500154771898554),(905,3252489),(906,3318025),(907,14315015698961427202052),(908,14499483139698522718212),(909,14610163604140780027908),(910,14794640053176776130566),(911,14942204997467551956996),(912,130869245478029966314749971),(913,14351918195407746891782),(914,633898146713357626210938224800),(915,14610172612439680614406),(916,1121522765616734407),(917,124825206662251983023669283),(918,9445818436615727816864),(919,130869835760325128897200163),(920,127243058301481241373081635),(921,3252501),(924,3252503),(925,2547993),(927,3449113),(928,3514649),(929,3547417),(930,3186971),(931,3219739),(932,14757800599428658323474),(934,233103042428978),(935,231453774987314),(936,11363433067675876884505),(938,188180185373013794954013704196),(939,235302065684530),(940,3514715),(941,3547451),(942,3383643),(943,1071984270166646959),(944,3219749),(945,3252517),(946,30829416388282042290593826),(948,13691822243),(950,3449129),(951,205513764180521758627308027908),(952,25502392433),(953,3219755),(955,136904097325209),(961,3416373),(962,3449141),(965,3547445),(966,23891632205),(968,3449143),(970,3547447),(973,3383611),(974,3416379),(977,3416411),(978,3219773),(979,188185324230183448801647394820),(981,1085497268340842698),(982,229254751731762),(983,3219787),(984,3187015),(986,3252551),(990,3449161),(991,3481929),(992,3514697),(994,3187019),(995,136904701624521),(997,3318091),(998,873800593164091450),(1005,2892117),(1006,3449173),(1008,187473309950002),(1010,873790697559441448),(1011,1035934577795940454),(1013,873787398353469464),(1014,1711436585461309493),(1015,873797294629208116),(1019,3514721),(1020,900826588974825544),(1022,3416421),(1023,3449189),(1024,136905372541112),(1027,1616836251590639624),(1029,24093122670),(1030,4685936919366223913033),(1033,3383659),(1034,3416427),(1036,3481963),(1038,32519827679035182930103067644340899849279394332676),(1039,3187055),(1040,1053948976305422442),(1044,3481969),(1045,1144020968852832382),(1046,227055728476210),(1047,136352462291090),(1048,8265069193209423577184),(1049,1135020367473262716),(1050,873798394140835894),(1051,12080996517),(1052,2292152470062705267505270049783812),(1053,11363757331797856657449),(1054,9298240007917838893258),(1055,1071983717927633042),(1057,190221820583962),(1058,923340188796805266),(1063,572019282465882192),(1064,37782916625420250870333460),(1070,128651249950725),(1071,68727060848713),(1072,4612194957624632320041),(1073,194072326029406),(1074,13208364209366475989071),(1075,1071986469458288813),(1077,1062978720179380399),(1078,77380144799410672119685280),(1079,210015244607591),(1081,11437233557518980210713),(1082,1148554810352296158),(1083,67405584373814655582396552),(1085,9445854494552153850025),(1087,1121528813467541688),(1088,762626076966171254961583095862),(1090,3025594821651047194649),(1092,1387139475112747028),(1094,9408713264989821378611),(1096,1121528812863561912),(1098,188186834760201105790816354310),(1100,180333329285137),(1102,20855925909872747059740678),(1104,93997598262078939068661795),(1106,131957099831405),(1108,195720318378052),(1110,1603407919570575428),(1112,13135225823437870047300),(1114,109411956125732189210689610),(1115,1144042956669296749),(1117,1612358492768493606),(1119,118760276246674),(1121,1085498367583789254),(1123,1058468521871622306),(1125,8892402629445491589264),(1127,72846562340409221231902864),(1129,195720653922377),(1131,1711436585125765173),(1133,1720444883556900943),(1135,68727060840521),(1137,1603468392710152260),(1139,11363464595622852968473),(1141,1585336894333083728),(1143,981897980142665818),(1145,486442641329258546),(1147,2793753),(1149,117269973957713831009583108),(1151,113261375971486),(1153,13825794206),(1155,140204444532860),(1157,1071983718733037726),(1199,1053942376752324662),(1249,118760544854169),(1250,1071986469458452675),(1251,3121509),(1252,68727060709449),(1253,14462598659850004201478),(1254,1582191371073917402547305542893572),(1255,2089281327771555914135819929124868),(1256,986402131136774339),(1257,127008492945609),(1258,1148547112361484495),(1259,1139541013624488080),(1260,3383607),(1261,1148547113099509926),(1262,1541626551262151142884897198227460),(1263,13792282050633323421748935245095288836),(1264,1541626553982603198922534064013316),(1265,1062978719374139562),(1266,1531268958182088729),(1267,1612350796187099174),(1268,1582216129875072045039775274549252),(1269,586854611093760847591421329563),(1270,110514207400086),(1271,8781708628913437245584),(1272,1139532216457855120),(1273,441402795825184788),(1274,16644915299),(1275,11437445227251558137897),(1276,1008898681950609445),(1277,3481957),(1278,486442641933279282),(1279,999920078253678739),(1280,3481959),(1281,272377942098515858390061039657),(1282,33249408106535627784601638),(1283,1067474072664383642),(1284,1630363545428901930),(1285,1148554810352320734),(1286,131404995477648),(1287,75264524615086170575544480),(1288,1630371791967707210),(1289,1085496718316355754),(1290,1121523314097201315),(1291,1630365194897940522),(1292,1071985917487964323),(1293,14832672962),(1294,1769969080590188548),(1295,8781695141206379839646),(1296,195720318345252),(1297,195719647010852),(1298,3383655),(1299,195735887642692),(1300,255045269358160792482652389396),(1301,11363757331797856657444),(1302,12064521930267762491398),(1303,127558852616358),(1304,4685968444563615531058),(1305,4685981958111477964805),(1306,9445818456959310561487),(1307,1391645274166149162),(1308,195719982514212),(1309,13208364209366475857993),(1310,140202431004822),(1311,101167351906343),(1312,3383679),(1313,2924853),(1314,3137865),(1315,1607829052335882248),(1316,3416405),(1317,22079488068),(1318,24785488329540690105483284),(1319,4612095878432830169113),(1320,3025518258807913087001),(1321,187473981096004),(1322,196268329041940),(1323,3514709),(1324,235850747641876),(1325,139101912670352),(1326,9187564043772244574344),(1327,1085496718383702182),(1329,14496292887),(1330,33249260510079333622497321),(1331,1040432681274646678),(1332,11585118260682169925658),(1333,3416445),(1334,1711436585461260333),(1335,129207314800794),(1336,169881123831858),(1337,1724940787072729136),(1338,27717001310),(1339,20737679454),(1340,1603350194404778020),(1341,25636626511),(1342,8519572712786697987837128723267588),(1343,1139543212781961360),(1344,25569517662),(1345,123709756735638),(1346,7379517353343062786102),(1347,3137877),(1348,59380205314121),(1349,130857454854345),(1350,1153061707843354831),(1351,140754603008207),(1352,1612358493171146790),(1353,196819494158374),(1354,196819964190790),(1355,1612358493171146822),(1356,3121493),(1357,14056689230934203318292),(1358,77380587593332631719747760),(1359,23891599365),(1360,210563053944868),(1361,572017632392806436),(1362,4611956265194912890916),(1363,3137893),(1364,1720444883556876367),(1365,28186746993),(1366,69827377856606),(1367,495455339551465542),(1368,69827377897566),(1369,127006881472551),(1370,227057674862686),(1371,1607854893543776350),(1372,132506722296015),(1373,9187491977381039751304),(1374,999917878425231510),(1375,1013428677307342998),(1376,70124486727690471777525896),(1377,118761148981398),(1378,9445818463007429755055),(1379,77380144848956314797605033),(1380,227065191194718),(1381,127007083143318),(1382,7600842271575050961040),(1383,195735887355940),(1384,1035941175671111782),(1385,77379554490082916455153817),(1386,1121496923267866760),(1387,84627500836372126210662420),(1388,77380144830941916288123055),(1389,1067476271016558792),(1390,72846340961485181808869520),(1391,8744810656961022754960),(1392,1153061707239186576),(1393,1139534415682797725),(1394,1085495069048692899),(1395,70126220762173494508462216),(1396,1603343596931948585),(1397,27717001326),(1398,25569517678),(1399,69827377872956),(1400,136355617038435),(1401,1663173),(1402,57491281268285435705404506314727538692),(1403,23958536260),(1404,59380540784713),(1405,1071983718196175011),(1406,23958888556),(1407,68726725296196),(1408,100065961246871),(1409,11363464596172608782361),(1410,25502392427),(1411,186922480082969),(1412,126457461932231),(1413,130857387499689),(1414,508967238213836873),(1415,1765453939715137602),(1416,7343049350197241128486661276581930),(1417,1603343596932317252),(1418,195720653922372),(1419,4685968421471253839910),(1420,205521017735412419855581757444),(1421,9445579743086698168480),(1422,4612122919273658540085),(1423,13577366650332568428592),(1424,13577312605488510935113),(1425,187475122028604),(1426,209464213651492),(1427,1612358492768493638),(1428,486442641329111076),(1429,210563725279268),(1430,486442641329299476),(1431,70730351788226115544768659),(1432,945879890288338208386951086135),(1433,12544920960799798345781),(1434,1044962120432017571),(1435,1071983718196240547),(1436,9335137999664952508592),(1437,1720444884228071518),(1438,22817759305),(1439,102266125508775),(1440,486445388296265769),(1441,25502916733),(1442,1860040527677153333),(1443,1612349146650828835),(1444,1085497818096042128),(1445,29621376075439943899824169),(1446,3449191),(1447,3137895),(1448,1612349146650714147),(1449,1724909447299874854),(1450,33249260510079333622521897),(1451,132506654728361),(1452,1585329197751713865),(1453,13208364209366475661353),(1454,11363446580124630417433),(1455,1630365194897940554),(1456,195728975347780),(1457,1603340847884443689),(1458,1612350796187099206),(1459,136905171460297),(1460,563009333559541840),(1461,209465488818270),(1462,572025879535648862),(1463,25703718972),(1464,628946084214071732560241180846),(1465,3121511),(1466,569483248557709473859642834972),(1467,208915598368821),(1468,28186746940),(1469,208915598811243),(1470,8781695141206178521257),(1471,23575750731575332442406918),(1472,1896077572711030825),(1473,1387141124380196893),(1474,1071984270166532259),(1475,2089281327771039405301756061679620),(1476,122060287697055),(1477,4685981958111276711986),(1478,140204713033950),(1479,1477242806694649926),(1480,22817611796),(1481,1603350194404778057),(1482,8523395668385687912600),(1483,1657393389933281360),(1484,140203907670238),(1485,1414163272303042586),(1486,140204444598494),(1487,131405465313438),(1488,24764194929),(1489,563012083211141200),(1490,1148554809949610206),(1491,1148557009912447198),(1492,70125113957525223174881433),(1493,128656686538949),(1494,32644797429120939409686569),(1495,15705358435),(1496,14899789983),(1497,229253677752355),(1498,102266795630643),(1499,53881573285924),(1500,441397848358428713),(1501,4612194984016065863753),(1502,231452701007907),(1503,196819964190758),(1504,8892402627797768020144),(1505,9445854480807251869865),(1506,14497136735),(1507,118760746279062),(1508,1720444883825385566),(1509,1153058407294894249),(1510,127558852591727),(1511,210564866211900),(1512,1153058407294771353),(1513,12080865429),(1514,486447589735604274),(1515,1044962120431952041),(1516,70125113957525223174865049),(1517,210015244525599),(1518,9187559534671232942104),(1519,208915598319645),(1520,69822808711140571769716880),(1521,77380144799411771899748512),(1522,65289410679062857581273236),(1523,71939757236704607144108230),(1524,1062978720179642575),(1525,9445818463007429746864),(1526,9445818460807802511536),(1527,9445579743636118282393),(1528,130857387548838),(1529,65289632134584929007206536),(1530,1058467972988494031),(1531,65289410679062857581273238),(1532,8560293671679284551816),(1533,1396148323836420134),(1534,14499618266382263214146),(1535,130857387499686),(1536,195718640074773),(1537,11363446580124630458393),(1538,4058747612061388652585),(1539,22817685581),(1540,127008492822678),(1541,12064467880474358890500),(1542,210563054059570),(1543,572011035054719026),(1544,421968579602571825396126138426734550319110),(1545,4605253625684767295239665535438140985753780228),(1546,1878054926186668085),(1547,8855491124149307170868),(1548,1008921229187940551),(1549,228706942304350),(1550,4685954936513512489010),(1551,1477295581642145860),(1552,13208440772759499759657),(1553,11363460092572981370921),(1554,1585320401457225801),(1555,140204444336311),(1556,11437445228900892729385),(1557,122060287697049),(1558,9371954918371161071799),(1559,9445818464107209818285),(1560,131404995420304),(1561,11363464594523139940377),(1562,14647124667723489001476),(1563,756688303839051797),(1564,3121467),(1565,106394327247843223942012952),(1566,1715924790650994720),(1567,1751945887061426180),(1568,210015244656687),(1569,572019282465841222),(1570,4169446090902021226537),(1571,16980328538),(1572,1612398076529352807),(1573,25502392397),(1574,210015244656743),(1575,107605761513880960587153444),(1576,20737679470),(1577,77380439920273909521522832),(1578,1531333836549013556),(1579,1085496718383702214),(1580,1720568580225638479),(1581,1603340845535633449),(1582,1657386792662081613),(1583,130857387450534),(1584,12101424440460393652249),(1585,927837191354384408),(1586,1387141124581662749),(1587,1071986469458256035),(1588,4103490942438558604681512558470662736918396932),(1589,9187523498183606435976),(1590,11437233557518980210715),(1591,186921876103193),(1592,195720318099492),(1593,4169459615997574783049),(1594,229256563482677),(1595,22817759252),(1596,17114800353),(1597,15348663916668605882418),(1598,187473309876274),(1599,6369374840931826283952349406003218),(1600,8892344074404938457248),(1601,9335137998565172445353),(1602,8560262138234951712904),(1603,462796979918535004008360628671263985942532),(1604,229254751510547),(1605,1769960285570908164),(1606,118789505801816912536059908),(1607,132507124949193),(1608,180324806475784),(1609,6715425547391542304807),(1610,8855491096657959706676),(1611,927841590474686518),(1612,562982392772861993),(1613,8707921669664318021834),(1614,1603350193397932105),(1615,31132533349958230368206889),(1616,34156102471269691221917746),(1617,633897843965326331745379377305),(1618,22817447955),(1619,1715923141182242890),(1620,208915598368797),(1621,572025879535247413),(1622,170980635459634),(1623,1117019159948812395),(1624,9445818463007429755053),(1625,1071984270166581417),(1626,74961001748459372992938128),(1627,510089935508051612032952303656),(1628,1720444883959636011),(1629,209464213651524),(1630,4686035998008068759605),(1631,72846340934460285912662152),(1632,186923084062745),(1633,9445854494552758141129),(1634,927840490963058740),(1635,209463542431794),(1636,8855310942778535420013),(1637,170849024859902946555495235588),(1638,963155738054457713162245505030),(1639,71939609554645283163668642),(1640,9187491959788853690504),(1641,9445746397715736690841),(1642,245135098992517561557031370756),(1643,1067474620406661264),(1644,1751954682080706564),(1645,186924291891220),(1646,102770058352516034199961620),(1647,229255489929266),(1648,132506923622601),(1649,229256563671090),(1650,3137883),(1651,122059280818326),(1652,34156102471260893316792361),(1653,122060287893705),(1654,1062978718233223331),(1655,140202229752009),(1656,1139541013624758416),(1657,9445818464107210014889),(1658,107605761446326966176481300),(1659,195720317820963),(1660,32644797429122588677054489),(1661,32644797429120389653872681),(1662,990912328102273171),(1663,68727060840516),(1664,14462751801482010001480),(1665,1603350194002083876),(1666,986391685037899923),(1667,1585320401456848921),(1668,1148556457270427772),(1669,3984938117769621577753),(1670,1058467972988494019),(1671,210015244574767),(1672,186922480279625),(1673,9445881522198507405436),(1674,70124486750212318741995656),(1675,1153061708111790287),(1676,94569275646117),(1677,6641602579141110317219),(1678,140754603040975),(1679,1135030266299637957),(1680,131956429430987),(1681,9298240000220385206481),(1682,195720318345284),(1683,113261375897751),(1684,99140772681492845214572614),(1685,1153061707239186583),(1686,837756402579759255),(1687,1080966173539803194),(1688,1148554809076932759),(1689,136904298971334),(1690,1135030266232406189),(1691,8191340768108593004690),(1692,837761893560393765),(1693,594280738954618916048625680437),(1694,563009333626552370),(1695,1148554807666696244),(1696,1053963822665654466),(1697,837769598329061427),(1699,460568100888216581644053045300),(1701,71032472490597289571868724),(1702,1121528814340202719),(1703,122608902529182),(1704,130857454854367),(1705,120407194763411),(1706,68726725369924),(1707,8389484612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475457,get4 s2475457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331449f83651a8d 0x1a4c4a8852d184e 0x156c379c1750d2a 0x25442f289491a7e) (w 0x220e34a894d0d26 0x220e441859d1aa1 0xe945ac80810fe5 0x25342f288831286)) (q (w 0x251c282869312a2 0x3312441c69518f2 0x17342e7846104ea 0x5d434a85351296) (w 0x126c293894494c3 0x29842eb86950de6 0x220c6a689490ab6 0x141455646f38d2a))) (q (q (w 0x1a4c4a886f312a6 0x2d2434246f38d2a 0x151602f85450316 0x1bce37985d714c1) (w 0x254c441c70d1299 0x191432486351292 0x298602c89408c93 0x252c32481751989)) (q (w 0x11a434989510a6a 0x212379c6950de6 0x217c67f40e781ce 0x34fe15182d6984f) (w 0xe943498c2712a1 0x131c6a2c9430d2a 0x274c6a24d478d2a 0x351634a86f31a8e)))) (q (q (q (w 0x254c23880611285 0x17946a289490e1a 0x1bcc34a869312a2 0x1a4c57f895088e3) (w 0x25244a183a50ab6 0x307c2ab4d458d2a 0x331440781670f82 0x183432486330afa)) (q (w 0x12dc1d98b090b9a 0x254437484c30972 0x11c44a6855b0d26 0xe9429a894b0de6) (w 0x59e34a89491286 0x129c60fc49b1289 0x20240b58a4909de 0x1924319857d198a))) (q (q (w 0xecc58485cd0c1a 0x25342ad84b9096e 0x14d44a586f308e2 0x1a4c4a88949074a) (w 0x1b0a6a3c6951286 0x202c4a94d4990ae 0x253430686f310ea 0x1a5429a894b08e2)) (q (w 0x3d464989269a9b 0xecc0e584bf042e 0x33146a6857d177e 0x18343248633106e) (w 0x1a4c4a885cd0ba6 0x1bcc238894d0ab6 0x324e34a85351296 0x33126a6c8530d85))))) (q (q (q (q (w 0x19243198d5982e2 0x11c44a6869312a2 0x356e34a85351296 0x19fc07dc45701f5) (w 0x324c58484bf1ab6 0x1a7435284cb009a 0x175c0b38d470d42 0x11c44a686f31a8a)) (q (w 0x59e02f86951292 0x1a7c340826b1ab1 0x12e4238894d0b46 0x1bcc26384b70786) (w 0x14d44a585d70b9e 0x19246ac4c938d2a 0x14d44a5869312a2 0x12dc1e184b90d2a))) (q (q (w 0x162324c6f3098e 0x324c4484d458426 0x1a54238894d0c92 0x2bb43564649898e) (w 0x2544649c60d15db 0x253443a89530d26 0x1a5429a894b08e2 0x307c69e4d478de6)) (q (w 0x156c349895109de 0x1c9a60fc6950de6 0xb5c3618a7b04d2 0x12743c88a410df2) (w 0x34f44238841093e 0x8ec4a082a30d5a 0x3c449f88bf0322 0x21c4453815901ea)))) (q (q (q (w 0x156c349895111ba 0x11c44a6887512a6 0x36c34a85351296 0x3512134c6f30972) (w 0x172c340869f0dd2 0x2dc49f82a3183e 0x9ac4a087ef01e6 0x331411c823704e6)) (q (w 0x21d441b8d4704d2 0x14d44a58471129a 0x9a637984b90d2a 0xb5c53d8bdb139d) (w 0x210424e87911482 0x1ab469e8947108e 0x28c05b84e909ea 0x1a4c4a888dd10e2))) (q (q (w 0x253443a89530ab6 0x14d44a586f308e2 0x2f9234fc0db0d2a 0x54c02c8a7b860e) (w 0x16260fc4f5029e 0x2f4c0a38a7b141e 0x283e34a8c1f09d2 0x69c0e482f51121)) (q (w 0x2dc58088bf03d2 0x106450785f90972 0x12dc1e183bf0bee 0x18d42e78b490baa) (w 0x14d44a58875098e 0x1a543798471129a 0xaac37b41e980be 0x1bde6458d3d094e)))))) (q (q (q (q (q (w 0x1fbc079869f127d 0x272c37b81910552 0x29043fb8bdb18b2 0x211c420884b0fba) (w 0x13a427a86ad128e 0x237443888a703d2 0x254c2ad869312a2 0x2d2412e84b910ea)) (q (w 0x17542e785f70832 0xefc32482690c6a 0x168c37984b70786 0x252c2638471129a) (w 0x7a602f86950a6a 0x25046a580090639 0x17e42fb841903d2 0x252c31a85cf0baa))) (q (q (w 0xefc32482690a6a 0x168c37984b70786 0x131c34a8471129a 0x12dc1e18d5900be) (w 0x25240b384c70972 0x2da20b3c6950de6 0x1a1c340846d0bae 0x18bc481858e83d3)) (q (w 0x165c55c85351296 0x59c34a8471129a 0x1bcc0b884b884d3 0x11b433f426984d2) (w 0x1fdc35685370bae 0x1b14429885914d6 0x9a434e84c3128e 0x254c0b3862f0b2e)))) (q (q (q (w 0x14d44a586f310ea 0x1a4c4a88471129a 0x5c405c42698d2a 0x352c27481530c93) (w 0x1064662808500de 0x9cc0d2824f167e 0x173c3408391085a 0x18bc2c786f30b9a)) (q (w 0x14d44a58c5708b2 0x11c44a681670b2e 0x2b6a127c05f0d2a 0x116431784f5191e) (w 0x2d240b3859718ae 0x11c44a685351296 0x1fba34fc05f0d2a 0x49c0948cc515ca))) (q (q (w 0xe4420c869f09d2 0x165c62b84590de6 0x25342fb8b4902ce 0x1a5429a894b08e2) (w 0x323c62a469f80be 0x1f7427789450936 0x2cfc4238cc5024a 0x1a7c50986ad04e6)) (q (w 0x93c2eb85f91692 0x1bcc349895108b2 0x252c317858f18ae 0x25340b385970a6a) (w 0x49602f869508e2 0x251c26181830aad 0x78c02c41838a0e 0xc744a08d53010a))))) (q (q (q (q (w 0xe442e584f502a6 0x49c27784e90012 0x21d44a98183128a 0x9a42c78c570de6) (w 0x49433f8b490bf2 0x252c0b3862f0b2e 0x1a54238894d0a6a 0x2ae4662418380be)) (q (w 0x494343826d0306 0x14d44a5862f0b1e 0x11c44a681670b2e 0x1f7451341258d2a) (w 0x60e35688470ffe 0x250c1d2869312a2 0x252c0b3862f191e 0x1a54238894d0a6a))) (q (q (w 0x3c60788084849f 0x173c13981a5198a 0xf3425c824f0bae 0x1bcc092869d1572) (w 0x252c317858f18ae 0x25340b385970a6a 0x1af2092c69508e2 0xa5424784fd14b6)) (q (w 0x59e02f86810cfe 0x1a22127c29506f9 0x18f436642698b4e 0x14d6092894e88e3) (w 0x137c26d81610241 0x1a763778cf28243 0x2b0a34fc5a71751 0x4ac18e46f381de)))) (q (q (q (w 0x21c60b58d2c8def 0x163a507c5a1145d 0x49c2744a278b3e 0x117c1c88418945f) (w 0xc0c375887a94f7 0x3c00987cc90f7 0x8f2561c05f0022 0x2da62e985cd04ee)) (q (w 0x1b1c5d4cb4f177d 0x315613d81f0983f 0x139c696c14b10e1 0x118c6a2c4ef147a) (w 0x1644618858e9a8f 0x32da618c05f05b6 0x1c9265bc05f0026 0x132407b466d8cda))) (q (q (w 0x173a392c4b7097e 0xcea6a5c05f13ae 0x10dc24a433b80be 0x1826acc5530aae) (w 0x4c65a4d5b8bbe 0x9540e34cb580be 0x340e2ae8d029abb 0x4c008803d0b25)) (q (w 0x164e02f88ff001e 0x357e24e849f139d 0x27ba4ebc05f13ad 0x17c03749ef80be) (w 0x283602f8a0c80df 0x12a026c05f0099 0x17c4f8404b80be 0x296e02f8a5a93e3))))))) (q (q (q (q (q (q (w 0x29fa570c05f15c1 0x17c56f4a7f80be 0x2b7602f8adc95bf 0x13f25a4c05f1691) (w 0x17c00944fd80be 0x3e02f800e8027 0x232a008c05f0021 0x17c46748cb80be)) (q (w 0x2f8602f8be0919f 0x2b32629c05f18a5 0x17c1404acd80be 0x2602f80088503) (w 0x33c266bc05f19ad 0x18d4007405f80be 0xff44f44cf18c66 0xcfc19e806e9ac3))) (q (q (w 0xcd4199806e9ac7 0x8de11b80109acb 0x1c1631087051175 0xaac194832713b9) (w 0xaa618b83130552 0xc9e5748a431075 0x139c095841100dd 0xd0403749dd89d2)) (q (w 0x19dc12d43418686 0x166c641467d8cfa 0x33363138ccc9acf 0x2132431c8630a79) (w 0x2f8425f484d8e86 0x3c01e41ef83de 0x2da25f0c3cd079e 0x1d8c38d4d69882e)))) (q (q (q (w 0x35ae0088be08ec7 0xd546b6cd2705b5 0x35be1ab890305d6 0x20aa6b8c0f3097d) (w 0x1a126b9c00f0026 0x296c35e4d7584de 0xbb42cd8c309aef 0xd546b54d7983ce)) (q (w 0x16426b5c3cf06ae 0x317c01c4d7b973e 0x35fe1e6803c9afb 0x8426c0c1e7141d) (w 0x30e41884d83851a 0x16526c2c32511ae 0x14b447f4d8785b2 0x2bcc1f94d898a5e))) (q (q (w 0x362e13c81f087e7 0x20b26c6c1c10595 0x12445694d8f8556 0x12bc4ef84a695a7) (w 0x8624efca23194a 0x32826c8c2970b36 0x1bbc4364ca18ac6 0x35ce0088d7290db)) (q (w 0x334a6c9c2f90595 0x1b41a54cd38dde 0x1574479434b80d6 0xcec37b4d958bb2) (w 0x1bde2e785f71692 0x365e03784111195 0x139a6ccc43f0b99 0x36765798d9b8a4a))))) (q (q (q (q (w 0x12da6cfc29104b5 0x1fc4b34da187d6 0x368e49e89ad12a6 0x26c26d2c1d50e09) (w 0x2ebc5518caf995e 0x21bc55388ac9547 0x26fc4d889a9137a 0xdd41b98684954f)) (q (w 0x252c0da893486e7 0x369e5d78575115a 0x35a6d4c5630afd 0x536085810d029a) (w 0x26ca050c3250141 0xa745344b15962a 0x36b645285709b57 0x2c566d68b151371))) (q (q (w 0x4ca6d6c05912ed 0x1c344b94daf8292 0x1644bc896f1b63 0x1bbc3424db39b5a) (w 0x2a8655086c49b6b 0x1ac00a813309d9 0x641d78af302de 0x36e60d5894e9b6f)) (q (w 0x9f46ddc2750b9d 0x1fec51289e69b7b 0x26ec4b388b103aa 0x24f44e089ad136a) (w 0x36fe1a780109163 0x370e2758dc1825e 0x22944d985d91371 0x21543ff8b149b8b)))) (q (q (q (w 0x2c565d788b10d8a 0x5d46df4dc78a0a 0x36dc6ce8af31b86 0x8d611a81a69b3b) (w 0x26fa523c041148d 0xd544584aa19542 0x6fe0df825a9b6f 0xf861f0838d0759)) (q (w 0xfa61f484350761 0xeb41d880171089 0x372638689b69b87 0x372e4d98b131371) (w 0x2dc5808daf021d 0x37361bb84bb1b5f 0xf84342835506e6 0xfac137827d07d2))) (q (q (w 0xdce0458dc307da 0x29a6534875b0d21 0xe546e7c595154d 0x374613c827d07c2) (w 0x37442ce85a91629 0xe541b9835b06aa 0x13b46e184e70a0a 0x26da1b9c08b15e6)) (q (w 0x21543ff89b11626 0x2ebc589c9bf0d8a 0x37361ba8dcc962b 0x1af46ae836f0421) (w 0x16542d68dcd0d2e 0xdcc1aa8b390d26 0x13b46e183eb07da 0x22c13e827904de)))))) (q (q (q (q (q (w 0xfa41f08af31b3a 0x26c458289bc86df 0x26fc362885314d6 0x157446f43738a0a) (w 0x26d44c489c11376 0x3c42283ae87db 0x2bcc27648458026 0x370c6cd88449b87)) (q (w 0x25ca6cdcaf302de 0x1a2c34689711b2a 0x2c52346cb1300b2 0x366a346c68d0b42) (w 0x2c4e1a7836f86de 0x22fa58ac59f199d 0x4a667c3ad07d6 0x4c46678d958a4a))) (q (q (w 0x2c4c0b78d9d09da 0xdbe1b78af309ce 0x2c4e4b988511299 0x2a8265ac00f1969) (w 0x34e44a04aa18352 0x25c42ed8972999f 0x253c14e83109b37 0x32544a94dc392ea)) (q (w 0x26fc6dc8938992b 0x19544854db992ea 0x12dc2658b009b9b 0xa746c24dd1897e) (w 0x280e16f8a029b0b 0x26ec4d68bbb1345 0x2eee4da89c11312 0x25944d58c211275)))) (q (q (q (w 0x2d3c4374dd39366 0x375613e85cc969f 0x2116579884509d9 0x375442288c709cd) (w 0x26a2422caf302de 0x231e4df89bd1b92 0x21166ce884506dd 0x21a5facbf5001d)) (q (w 0x195a6e4c27d138a 0x22441785a30b3a 0x1b2c2348013075a 0x33f42738dc90b9a) (w 0xdbc6ce8af302de 0x368c4dd436f908a 0x52c0b681328d97 0x29ac3568dca908b))) (q (q (w 0xd6c0094cfd8ffa 0x211427781750a56 0x2ebc57f4d9d802e 0x13ba6d1cdc515ff) (w 0x2bcc50d8017108a 0x9f46e74dc986de 0x2adc4d54dcf84f2 0x2ebc6d189b91b96)) (q (w 0x168c2d4859d1b6e 0x5d46ca85051b9e 0x2bcc1ca8d9d1b92 0x10ec1d88a1b07c2) (w 0x2a8412d4ab786de 0x2ebc137827514b6 0x141413e82790b2a 0xa5459c4aa193e2))))) (q (q (q (q (w 0x365434b868c9b2b 0x27c4550801308d2 0x149c0ba850509e6 0x211455b84ef0d26) (w 0xfa450d83b1002e 0x10ec1ca8af307c2 0x33fc4db43e186de 0x2eac277468d937a)) (q (w 0x33f2422c08d02da 0x23c1b64aa19b8a 0x2eae13e8d74956f 0xeac6d0843b0761) (w 0xeba1d5c36f0876 0x13842928dd50026 0xdbc21d83ab02ea 0x30a44b143ab87c2))) (q (q (w 0x1e444ba89391352 0x30a6234801287c3 0x2ada674c2a319d1 0x2dec4a54ab7811a) (w 0x1ab267ecb77129a 0x165267eccfd1b36 0x1494481801304fa 0x13d40374d9b82ea)) (q (w 0x368602c89789b3b 0xdba6d1c1711a4d 0x149c25b4db79436 0x372450686cc9b93) (w 0x5d44224dcb8a4e 0x14ac31e846a908b 0x373e1b283670026 0x36f44e286330025)))) (q (q (q (w 0xfa46e7817506e6 0xeac6db838f071a 0x19d4235801286e7 0x19d633e825b1756) (w 0x13bc18d89e3154d 0xfa46e7839506e6 0xeac6db838f071a 0xdbc21d83b10b32)) (q (w 0x13bc18d867486e7 0x4c34b8469038a 0x64422834f1b2a 0xfa46db838d071e) (w 0xcf421d83b10b4e 0xdcc1d5836f13e2 0x19d411985d28ceb 0xeac1b7837313e2))) (q (q (w 0x1a321b9cdb7071e 0x12da33ac9b10aba 0x1494235467d9b36 0x3724327834f0026) (w 0xe3c1d588450cfa 0xfa41b98db7071a 0xdbc21d83b107d6 0x13bc0ba8c2886e7)) (q (w 0x174c6de89c50636 0x36dc1b9867d871e 0xd7c0d843738756 0x1a36137825a8363) (w 0x6c46e349c584ea 0x1bc095815509de 0x20246e941b193e2 0x37145d78aff1542)))))))) (q (q (q (q (q (q (q (w 0x145c23548b19162 0xd7c4584aa18026 0x1a434985031542 0x16741a9864f0362) (w 0xec41f485a30b52 0xdcc1b7843b072a 0x21141c6838f0032 0x6c61d58db70cfa)) (q (w 0xdbe4d38621135d 0xdbc30b86111349 0xdce007813286df 0x36d21c7c1b512a1) (w 0x350a1d5c63b051e 0x319c04243b1976a 0x193e093812d00de 0x320211bc2370b9d))) (q (q (w 0xf8442a467d830e 0x2116386896087c3 0x212458c515096d 0x8bc2e74aa1825a) (w 0x25cc5bb894c954f 0x22c32b864e95ff 0x440158d729853 0xae007883315a2)) (q (w 0xe2633c18917c9 0x2bec41f40b38166 0xa8c4b14d439216 0x1d8e3b181b89ae7) (w 0x234614852909d1 0x366e117868c9853 0x253264dc4151935 0x19826dbc97300f6)))) (q (q (q (w 0x17940504dc78bb6 0x34ee69d89408143 0x2dc66ea8c9b16e1 0x75430b82e3162d) (w 0x2524493890f127e 0x2d4a6e4c07b129a 0x75430b86c305be 0x26e449d895112ca)) (q (w 0x34ea5a9c3b11356 0x2d4e1d88b531b92 0x21c04480850055 0x17346ea86569b93) (w 0x8d611a80109b9f 0x374e4dc86111381 0x21c04480851b99 0xe3e1c7893a9baf))) (q (q (w 0x425b5c36f16d5 0x16520f5c23503d6 0x29ca11ac46508d2 0x1af2539cb3b0c22) (w 0x174a6ecc3370dca 0x20d218cc4ed0632 0x11a43424da59b4a 0x8b43464ddb88b6)) (q (w 0x31ca346c333045b 0x26ca6eec55d0c22 0x8b40374ddf8aba 0x37744d0422d9aca) (w 0x248a6eec9b3130e 0x37864c3893b005a 0x4a6f1c4690ca9 0x26e26f2c5250a52))))) (q (q (q (q (w 0x25426eecdc51bba 0xe425e4de19bc2 0x4bc2774de7807a 0x2c9c4d84de98026) (w 0x1b469a4deb9352 0x37b620980129a6b 0xa1e391877b050d 0x9a6f7c62b0e45)) (q (w 0x12fa013c0131a4e 0x3b426a4df19612 0x13bc58484b7097e 0x3ac6de8027025e) (w 0x37d62628cd29be7 0x154a6cec4f11b39 0x37de6ce855507de 0x1ba5b2c3b316c9))) (q (q (w 0x13a4273812b081a 0x37ee1df83929bf3 0xe4c2e684671b9d 0x5d465a4dfd882e) (w 0x18f43424dff9b7a 0x14ae29584708c7b 0x359427685cb0639 0x380e20f806e9c03)) (q (w 0x3816192829d061d 0x12e2703c12909d1 0x2c9a1f3c4bf07ce 0x11242298827169a) (w 0x38261fd85c08893 0xf2705c4791311 0x29ac5824e0d877e 0x38460da8d029c1f)))) (q (q (q (w 0x154240ec6291039 0x130428a8c2f1b3a 0x1542709c6ef0922 0x2b4a70ac4910982) (w 0xeea70bc6ef031a 0xe0a1c3c453070e 0x17bc2b84e19889e 0xeec2c04e1b874e)) (q (w 0x27a002c005039e 0x2d840d8409f84a2 0x10442204251872a 0xd4019858096c3) (w 0x104427884409c3b 0x62c6fb4e1f8bee 0x17e46174df780de 0x12443778df71c43))) (q (q (w 0x74c3158bbe9c47 0x38961e18d6e83a7 0x389e2fb81b11c3d 0x1102714c05912d9) (w 0x17d4208848d09ee 0x111e223857c9c57 0x380265bc00f196d 0x105c6fd4e018256)) (q (w 0x6fe11881be9c5b 0x38be2f78afd1c35 0x2c6c4b1880b16b5 0x18cc31a8cb5030e) (w 0x37dc71182950c1a 0x124471383410dde 0x32d431a8d749bef 0x1bbc6fb851b0a2e)))))) (q (q (q (q (q (w 0xf0c5f34d758922 0x32d25f3c633090e 0x3ac6fbc34f06a2 0x1411483129c4f) (w 0x13a45a6879b0222 0xca428188471082 0x16d438c81371952 0x17c457e40058ee6)) (q (w 0x1ed4002422983fa 0x74a002c9cb0e4e 0x156c002862b1016 0x13bc43883e6800b) (w 0x1434002806b0822 0x224c1e985050a16 0x25d471789011192 0x35d44cf82291c4e))) (q (q (w 0x24e44de85b10ab6 0x11f429b43139352 0x258a718c99f1017 0x38c43148b5b1ade) (w 0x1fdc654805d0fae 0x214c42c8b4d14d6 0x240444986c510aa 0x38bc1e9865b17ce)) (q (w 0x26a718c2290ab6 0x1f5c405862916a2 0x1fdc654805d0e36 0x214c42c8b4d14d6) (w 0x20bc05186c510aa 0x149465a8635046e 0xf4c32d8e2d0a52 0x38bc48088c91126)))) (q (q (q (w 0xc4c71882290ab6 0x35d44cf8e2712ea 0x26a42ad89390b62 0x32d204dc9bd0362) (w 0x2f9c2ab8635030e 0x124428a84c11c26 0x14f2189c5b10dde 0x1f5e4e5847d02ba)) (q (w 0xc4c02c8e2712e9 0x214c437409b8136 0x26c470789b11352 0x16f2405c9bd0627) (w 0x16f64d489b10c42 0x25d204dc09b1015 0x253c279815f1bee 0x296c34b86bd01d6))) (q (q (w 0x26c0d88e2b0dca 0x7541dc415f8b62 0x258c06d8c2105be 0x1a5c4a7834d07ce) (w 0x24e44d485b10a0a 0xee60af89b10136 0x1c140ea834d12c5 0x57c4d889390772)) (q (w 0x13cc70a415f9352 0x25d4372869700b2 0x130438843b98a0a 0x25d4372869700b2) (w 0x26e2d8809b02be 0x272a0afcd9d13b9 0x211c38c8b4d03a6 0x14343568e2f0452))))) (q (q (q (q (w 0x14140af899f0a16 0x156c48088c91126 0x38025f3c1370bae 0x2aa43eb4d759b3a) (w 0x29043fb87d303a6 0x21044258719169a 0x1ab47178229108e 0x224c1e98d75133e)) (q (w 0x175c2ad89011192 0x24e44de8be7026e 0x2d242fb85b11352 0xc4c04d865b0bf2) (w 0x14147114313937a 0x38bc11480048faf 0x1f5c4cf850b0a1a 0x2404464889307a6))) (q (q (w 0x14144ba89bd0ab6 0xf8436240059272 0xd0c58d837d05ba 0x253c1928cf88687) (w 0x320426789210686 0x24e44d48d9d0316 0x2aa423e43e192ea 0x29043fb87d30a7a)) (q (w 0x8a4420884b0e32 0x5dc2ad86ad1c5e 0xf844cf80590686 0x2d242fb8137000a) (w 0x16c41e9865b0bf2 0x24e44d489011126 0x19ac33d86770bae 0xc4c4ba89bd0136)))) (q (q (q (w 0x4ac27440059016 0x29fc2d885050772 0x1404d860113e2 0x2d8c34b894e8627) (w 0xc4c36088550ffe 0x142fa89b10c42 0x26a449c809b0bae 0x8cc0e0825a800b)) (q (w 0x387a04dc3390526 0x62c3964313891e 0xc4c04d833b00de 0x4ac277409b8362) (w 0xee60a982ca8687 0x105c0758dbd1bd1 0x11f6324800e87c3 0x26a2d8c039097d))) (q (q (w 0x1044676409b8dde 0x1bbc0c3872c8c93 0xc040c6837c8cd7 0x15346788db48cf7) (w 0x10c1ef47d3830e 0xb2c5fa80d48faf 0xd04335867b1b36 0x1a403682f90dde)) (q (w 0x96a335c1c10526 0x37c212dc1bb0462 0x34d427484e710e2 0xb2c3e980d49017) (w 0xbe4377872d0cf6 0x2f9e377872c8fa7 0x35a25fac635046d 0x2fd40084cf18032))))))) (q (q (q (q (q (q (w 0x28bc67cc0eb17eb 0x1c7409e8748945f 0x2efc3158317061e 0x127c3b78193032a) (w 0x51c274471d8d1e 0x106a0a3cd9d0aaa 0x2d0c3e947498112 0x28bc703882e8fa7)) (q (w 0x20ba189c31300de 0x28be1198d0504b6 0x32a438b8def0d85 0x37ca6b4c50b0a1a) (w 0x142d385050136 0x26c2eb80608137 0x142d389851352 0x32458c409b937a))) (q (q (w 0x28ba6bac4af094e 0xf8400282930666 0x1ff452489de9b37 0x37ce6a68def874a) (w 0x2f7c38b87230c56 0x277a700c55b018a 0x17c442387ff0fba 0x143471780611c02)) (q (w 0x277e1d2855b0a16 0x2d226cdcd9b02bd 0x19dc33c85f9028e 0x277c4cf8d9b028f) (w 0x224c282809b129e 0x26144d489011192 0x26e4de80050b4e 0xa4c03487d30cd5)))) (q (q (q (w 0x58438e466b8382 0x6545df84550552 0x129c3b7849d0326 0x1e6c64e82a99446) (w 0x21043ff87dd169a 0x7e426b866b108e 0x240446488930a0a 0x26141d289a90ab6)) (q (w 0xab44ba80050b4e 0x169c034880b0482 0x26c4de8505000a 0x6c46ce83128cd7) (w 0x2d343ce82a88627 0x215442987ff0fba 0xaa233bc3a50ab6 0x1ffc3ee8b4d0f36))) (q (q (w 0x19dc6b488471082 0x156c71780610be2 0x33c418942a9874a 0xaa44cf85050cd6) (w 0x26f404d8975055a 0x24044d485a7130a 0x140fc88931192 0xaa44cf814709ae)) (q (w 0x14140fc84d7055a 0x26a448088c91126 0x26f400285a7130a 0x25d20a3c09b12ea) (w 0x3245c842a996ee 0x12740d786f90e36 0x1d3c64e8a23093e 0xaa442387ff0fba))))) (q (q (q (q (w 0x24044ba829d0ab6 0x32ea154c8931192 0x253c15480c50be2 0x26141d2809b028e) (w 0x26a42ad80050b4e 0x356c4de409b937a 0x261404d89a91362 0x344204dc0050b4e)) (q (w 0x1b120a3cc9d0d16 0x2ec6c942a990a6 0x6a435884af063e 0x1ff45248a6b1446) (w 0x156c2d38985074a 0xe2a189c9bd0552 0x1eb415086f9076a 0x1c6c3e28c3f080e))) (q (q (w 0x3145ef81af0e2e 0x1ff45358a231c36 0x253c15483a50ab6 0x26f42ad880d0626) (w 0x232448089a9130a 0x142d384d71126 0x26f2189c5b50136 0x26e04d83130b7a)) (q (w 0xc4e04c80950a81 0xe2e4b6829d128d 0x101e6ca80eb0925 0x17d41f0833d145d) (w 0x17d4203433d8526 0x183427989f109ee 0x1d2c63f44078b4e 0x64c37d82bd0192)))) (q (q (q (w 0x2ac347849d0e3a 0x15d425784a7177e 0x1ffc3ee8b4d0f3a 0x156c361885510a6) (w 0x143419e8975080e 0x13cc120899f0a16 0x224c0fc84d713e2 0x14141d289011192)) (q (w 0x35da055c5a7130a 0x139c15ec4110bea 0x20bc05b84be867b 0xcf4338864f19f2) (w 0x13a427384111612 0x142d380ab1a1a 0x26a404d85050bea 0x14ec09f85f28157))) (q (q (w 0x2043fb84af184a 0x215442988590fba 0x13cc120899f0d8a 0x16d4355865b13e2) (w 0x4fe1d289011126 0x26c09f86e50679 0x142d389850156 0x17d40758dfe8157)) (q (w 0x2c42055c09b0156 0x64c3b7413f8332 0x1e3425388bb1bde 0x214c3ff87dd169a) (w 0x2ebc4378aa310aa 0x253c55181b7074a 0x232444981f90d2e 0xe944d889a91202)))))) (q (q (q (q (q (w 0x169c04d80ab130a 0x7041084005800a 0x5406a409b85f2 0x1e0c62787ac8157) (w 0x4c418433d8ffa 0x18041a386bc880f 0x170440987fa8b7b 0x37541a483728be7)) (q (w 0x1af4276816f0632 0x5be2fa80eb057a 0x151215ec78f05a1 0x17ca18cc28f0c6a) (w 0xa74416437387f6 0x17ce19e88088a8b 0x156c0da82df1842 0x8cc18e464f8536))) (q (q (w 0x19262fb86488cd7 0x1bc2338c4c10aad 0x1c5c33bcc3f1b1e 0x1600289be8cf3) (w 0x12da37dc4c1096d 0x84238ec55107ca 0x7846c1476f906e 0x1f4e386899c8f1b)) (q (w 0x2d82405c005118d 0x1a5c40548318916 0x185c128809c906f 0x20a432f846d0ab6) (w 0x215442b87ff169a 0x63426781de813b 0x2bcc43b41df8dce 0x29bc24b84ed09d2)))) (q (q (q (w 0x624087810d0292 0x9462fd89d709f2 0x125c1f883b31885 0x3a40858bd314de) (w 0x296c148825b105e 0xc0402484f713e2 0x38b426489b70c2e 0x30a46de8cb490ef)) (q (w 0x38b45b88c9b0822 0x77c4d481b110ee 0x16b42d5880b106e 0x1242648251000a) (w 0x16ac40581df0602 0x306a0efc0050b5a 0x37f45174251982a 0x21de19b89f10522))) (q (q (w 0x28be13981a503ed 0x1764264809d10dd 0x26dc30b81df1362 0x16ac2d680491352) (w 0x8cc682409d800a 0x1af46b1871083bf 0x1c4637388310982 0x326c1f38dbd1a4d)) (q (w 0x1c460d887109063 0x1c72551c6e70d79 0x1c442d5471d8a2a 0x1c4640584f3000a) (w 0x275c28a84c115c5 0x1440585ab0e22 0xf9c27180b88e23 0x1e1466e44e381e6))))) (q (q (q (q (w 0xb8436188550fba 0x20ba5b0c29d018e 0x258c271ce2d09c6 0x21dc12d897516c2) (w 0x13e406c8a5b0522 0x16ac2d684f713e2 0x185c41b894f1016 0x6c44d48005136e)) (q (w 0x22725b0c09d1242 0x1e1419e8081043e 0xb84361885510a6 0x138c41789630146) (w 0xa7448088c91c5a 0xa4406c897504b6 0x13e45b0887714b6 0x16ac2d684f713e2))) (q (q (w 0x156c41b894f1016 0x26a400289b70c2e 0x138e04e89210362 0x10446148dff1061) (w 0x6c47168b711936 0x6c627180050b56 0x138e510889d0ae1 0x20c60958a6f1bed)) (q (w 0x21de41687d9160d 0x6444e64b61853a 0x4a465a882f04ba 0x139c2748415024e) (w 0x224c282850b0a1a 0x138a417c9011192 0x343441744e38ab6 0x1fec52086c10a0a)))) (q (q (q (w 0x2d8424e849f09c6 0x2404464883112ea 0x4dc2eb86170ab6 0x267c0d889d709f2) (w 0x20dc4a7880b0e22 0x144db809d1242 0x20646a441b19352 0x1f62388c3fb16be)) (q (w 0x26a430b84a915d6 0x33dc61f8b06905f 0xa143ff87dd0ef6 0x2f24539885504c2) (w 0x139a3bdc5d90e0a 0x1c4630b85050e22 0x33dc1428c8d0ef9 0x9843ff87dd0ca2))) (q (q (w 0x1c145e48a7310aa 0x176446488930e22 0x13cc260871c8ca3 0x202c37380050b56) (w 0xe0c3e5877e8e0b 0x6bc60583ba8e23 0x1ffc5a68a211bd6 0x127424f86c310aa)) (q (w 0x31c3bd850b105e 0x224c0fc89f10482 0x17644d486171192 0x1c14328899f1362) (w 0x253c49081b11362 0x20dc04e89a9136e 0x16ac1e985ad03f2 0x35d2002c80b000a))))))))) (q (q (q (q (q (q (q (q (w 0x15bc255409d8bce 0x22241618c3f0363 0xfbe1f7810e8ca3 0x19462f386510e2d) (w 0x186c5df82610cc1 0x26fa382ca011052 0x3a401c4005800a 0x1dee29386cc8e3b)) (q (w 0x37c2405c18b0aa9 0x5c40b684ef07ce 0x18fc013882f8a4e 0x20c6293877b0a56) (w 0xf9c295863f1b45 0x20c629388310ef6 0x32d241bc0050db6 0x65433c4aeb8a56))) (q (q (w 0x1274188830f0276 0x129c25785f10d1e 0x1f741d28a2300c2 0x1ffc70d88410f36) (w 0x4ee2ad86b1108e 0x33ea075cb4901d5 0x2baa188c2a3064a 0x13ba33cc35d06b6)) (q (w 0x1dc457f4aeb8862 0x306e21f84e69817 0x3662614c35b1a11 0x1dc44d34c438822) (w 0x3c0088cc8989f 0x5a40b8810c98ff 0x28346a38d269937 0x32ee13e882f07ce)))) (q (q (q (w 0x22d2664c4151079 0x33761fd88b58ac6 0x351a678cd3509d1 0xe4c0444cf788ce) (w 0x244267cc46708c6 0xa12583c93f160e 0x111622282230e22 0x32d2388c4630835)) (q (w 0x332467dc35b06ba 0xd6c65a4c439886 0x310c4ea84e902da 0x145c68837000a) (w 0x285c12484449887 0x1ffc40c8a79116a 0x2dec21388471092 0x198432f89bd0cea))) (q (q (w 0x26dc4d8860f0bb2 0x7e426b8e0f104a 0x26a44de89b112ea 0x16b40028c43171a) (w 0x32ec0024445906e 0x111641b84450b56 0x16ae2738d2d09dd 0x253a2d6ccf70ca5)) (q (w 0x16b4366465385be 0x111436a88308b5b 0x12dc58485aa8ceb 0x20de2618a831063) (w 0x11fa621c4450b46 0x1eea210c4210fa2 0x2bf4456401d803a 0x82a23fc3a50bbe))))) (q (q (q (q (w 0x162105c04105c6 0x11fc4b88cbb8d2a 0x11142d286751886 0x11fc65d896888ff) (w 0x169433a8c430b46 0x32ec4bb447f888a 0x19d422285a508fe 0xe946aa447f9886)) (q (w 0x277c6f782a88ceb 0x8a6114855b1c5e 0x22bc4b6894112d2 0x16443c88e51256) (w 0x21d42d285a30d2a 0x12e2154c44508fe 0xb945a548319062 0xaa662182a893bf))) (q (q (w 0x164621c6950889 0x25dc23f88750b4a 0x168c41b82a9088a 0x1ddc4b342a9888a) (w 0xb45a5892505be 0x310c4a9829d064a 0x27044bc85a5127a 0xaa42d189890ab6)) (q (w 0xaa6222847f10ea 0x168c621883700b1 0x11fc43a896f0b4a 0x2b0a154c2a9088a) (w 0x1b341ad835d0c8e 0x1b64689447f8db2 0x2d2e6d889788eef 0x260a664c3a51311)))) (q (q (q (w 0x34265dd870d00c2 0x131c1f38d31096d 0x111415485af07cf 0x347413e80269a23) (w 0x1a9c2d686cd105e 0x34442d486a79062 0x15f2417c4450552 0x183c4da4807900e)) (q (w 0xaa46d94d1186de 0x326449e4d139886 0x254c5a989c112f2 0x31c5144d2d96a6) (w 0x247c4a681b51a63 0x182a6a3c93712c2 0x185c4e04d63887e 0x9e40fb4d699372))) (q (q (w 0x360e2d488369aef 0x37145dd8d091bb9 0x254c16f88609777 0x2d4e5a9893d12ce) (w 0x13a42738b091ba1 0x3d41aa8acc9a13 0x13346758a8301e6 0x111415485af1a26)) (q (w 0x351e2ad8d46959b 0x280a5a9cb531695 0x24ec4b28d690ab6 0x6340928d4716a6) (w 0x34cc1d983e50aae 0x13343768acd0762 0xaa422285af1a26 0x1f7425743e59886)))))) (q (q (q (q (q (w 0x2bfc1d280c7108e 0x16be4c18bdd129a 0x156c38688df1311 0x16a435088309407) (w 0x11121f2c44507ca 0x11141f283e70d4e 0xb9448843e58552 0xe9447143e785be)) (q (w 0x1f7402c85a912fe 0x11145bb88470ffe 0x310c4a482a9134e 0x1a9e1f2896f1356) (w 0x1ea471c0c119a9 0x25bc15484451b06 0x1a9c1f289ad07ca 0x20bc1f28c431292))) (q (q (w 0xd6416f895c8553 0xf964a4893310c2 0xe94016868f0e0d 0x24ac4b48ccf1226) (w 0x1a9e2ad805914c2 0x25ba417cc7d094d 0xb44924a6180b2 0x2b364a98989127a)) (q (w 0xaa25a9c3a5105d 0x1a22154c4450d26 0x53c1be4445886e 0x10fc222414f82aa) (w 0x5540a7850282ab 0x5562ad8b52829f 0x1a5426384cb0d4d 0x1aa40a7829714c2)))) (q (q (q (w 0x156c69844458d2a 0x34e4495891312aa 0x298425b83b300b2 0xc0c17883050d4a) (w 0x49434a82a9088a 0x52406a44458dd6 0x182433f40b5816a 0x349c20a846308ae)) (q (w 0x21c4035806906aa 0x342458484bf01ea 0x1aa426384e909ce 0x35622282a90dd6) (w 0x13a20a4c4c70d4d 0x29840a484b91602 0x35418182f1060a 0xfe206ac4450d2a))) (q (q (w 0x134c0248d1f1a46 0xefc1aa802a8293 0x12e425b80f50786 0x280c2d74445898e) (w 0x16be06a82cd088a 0xaa426581491061 0xb840638a9a8293 0x258448f8aff064a)) (q (w 0x1c34304c3b1129a 0x16be06a8b4b0b5e 0x214422282e112cd 0x31c2f28a03053a) (w 0x16bc49289bb12a6 0x1a546d98b4b0292 0x179c6f945af81aa 0x11144c38c730bd2))))) (q (q (q (q (w 0x270448288cd112e 0x2c62222c0d51372 0x222410f81b718ba 0x1e143a7833d1052) (w 0x1b0c42a885310ae 0x31c222896505c2 0x156c14e81491246 0x27044dc8d6912a2)) (q (w 0x25dc44b88cd120a 0x35434a8db30b5e 0x16be42f88de888b 0xb144e581af1919) (w 0x52448d80c718b2 0x221c5308bdb1882 0x1e144d688f5117a 0x25244b7829d064a))) (q (q (w 0x290442587f70d2a 0x313c42387dd1082 0x111406a89ab134e 0x26643e989a28293) (w 0x3540a484459342 0x1ac21886a281ab 0x3c0098d370e22 0x21d436a852b06ba)) (q (w 0x52606a8a0b0c7e 0x5b40b88df109dd 0x13bc23184c7004e 0x1b343cd8dab0222) (w 0xaa409286a906b6 0x2104358452b8db2 0x35409283250a56 0x14ac23f85ac8a57)))) (q (q (q (w 0x11fe06a86d90292 0x249c48683251605 0xf944408bfb03aa 0x1dc442387850f22) (w 0xc1469d83b10c12 0x11fc16e82fd0606 0xf9606a83590292 0x1b641f287770b59)) (q (w 0x153a06ac0d50292 0x35740e3837d04ae 0xa5c10c821b0342 0xf9617288848293) (w 0x11fe3748cc3106d 0x24ac48983e512d1 0x11fe23f80d48a57 0x13442a7c3050d51))) (q (q (w 0x1b5c69545ad8dda 0x182626184b91a66 0xb7417883031a59 0x1bb42d686950d52) (w 0xaa423f84c30c12 0x68c2e940d581aa 0xc1c35441a39baa 0x86223fc4d10553)) (q (w 0x1d140914609973e 0x1a245f584928c7f 0x1a962ec8c728d47 0x12fa06ac69301a9) (w 0x25fa353c4b90e52 0x26644d389a50d4a 0x22641908dee8d4b 0x28cc42a88530f7a))))))) (q (q (q (q (q (q (w 0x179c2f483a50d86 0x1b5e30b855b18e6 0x75e30d81d70afd 0x2dda394c30117b1) (w 0x335a3bbc29d198e 0x108c1c147d384b2 0x108e2118e188707 0x1bca2dec6e50b79)) (q (w 0x18046ca46f38992 0x20de2bd8d109063 0x5ba04dc2910135 0x127c390416f8dca) (w 0x59e37781668e43 0xc62428c5271a89 0x4c63f43198a8e 0x75e2b281d68a8f))) (q (q (w 0x330a0d5c2ad0355 0x172c4f545658dd6 0xae009802a8b97 0xa1a0b5c16b1b5d) (w 0x4c423e4287812e 0x526377814888fb 0x11ba42fc66718d1 0x17a4328446f8a7e)) (q (w 0x36f42198a7a8a7f 0x165448582750baa 0x2a3c366852f1206 0x20da328c6410ef6) (w 0xa84390477b8cb6 0x137e24d84de8e43 0x17a62f481b71441 0x2a7241bc0c90951)))) (q (q (q (w 0x20643a64881891a 0x4c00887f8910b 0x134c4484887801e 0x2d2c4bb48f5860a) (w 0x1a1c56d868093d7 0x168c2488ac49407 0x52443d4a0b8dd2 0x169415441498606)) (q (w 0x28ce1818bc29443 0x19e2547c8f51245 0xa8c60746798db6 0x2592562c55b153b) (w 0xd0c0754845908a 0x34d46b14343882a 0x2c0e20b8de895b7 0x1d3a0bec17d0a75))) (q (q (w 0x358c5034b198536 0x8e437b4a078c16 0x192419d4b538c6a 0x18cc008812f063a) (w 0x192611d8b530dee 0x1ac237bc2a70df1 0xec16d4a9b9536 0x240c16d4b538072)) (q (w 0x281e12c8a069787 0x4bc20a85cb004d 0x172e56d84e909ce 0x13ba5ecc2550391) (w 0x12e41c88bdd9602 0xdbc3524c0f896e 0x1a965d783ed1776 0x13a25ddc2f51795))))) (q (q (q (q (w 0x2c04621c4ef1a82 0x25f4469899a98d3 0x313c4d54c7f933a 0xfd421a8496989f) (w 0x2c245ee449787ee 0x31a25eec4b70972 0x12dc25c8c0f0786 0x32364e3857698d3)) (q (w 0x2f1a661cdd109dd 0x252a5e3c8bf01ee 0x1a3c1f24cc78bbe 0x254449d898719af) (w 0xb2688c9231bc2 0x18d41ea4d138536 0xc721eac4171bca 0x1645614d2b84ea))) (q (q (w 0x3bc17b8bc29a5b 0x1a9c20b80389787 0x34c6281812b09de 0xd441a78a6f004d) (w 0x37f46e48d398262 0x347c1a68d0915b6 0xa5c2d2814e9a77 0x1a963528d418dd6)) (q (w 0x2d726a2c34f0055 0x25944918d4785c2 0x25444b2829b12a2 0x2e419a80d89abb) (w 0x10541a786569b07 0x172c11d8ced0b9e 0x34246a085cb9a76 0x195e3498303069a)))) (q (q (q (w 0x33ac44883511a89 0x34ee3498303098e 0x34ec68486570d49 0x195e3498303069a) (w 0x1a9629485251a89 0x13469dc9030431 0x21ec14b85a50996 0x149434983030d4a)) (q (w 0x35126a0c6570a52 0xc0c6a084c71122 0x195c29485250d26 0x34c66988d088caf) (w 0x1a4c35286930b95 0x330c1f0803c8b97 0xf8669884110bee 0x37440fa80091a55))) (q (q (w 0xd0c0e483d1034e 0xf8400c823b0c92 0xd0e6848d351a72 0x20d43f58d130fdd) (w 0x3a1f0c7e50ff2 0x14a42928649869e 0x22fc26583e08fd7 0xf543f586951b7e)) (q (w 0x172c1a185250a52 0xd0e3498657069a 0x379c059834f08f9 0xf0c0b88d4487c3) (w 0x1a9426384b70972 0x3da2e5c3430d26 0x303c1f0801506a2 0x22fa1f0c4b919d6)))))) (q (q (q (q (q (w 0x14a41ea87eb1b7e 0x172c47a83e10a4a 0xd0e1a68343098e 0x34121eac03d0b61) (w 0x330a004c1310012 0x241ea8ded0792 0xd441a78027047e 0xd346848d350686)) (q (w 0x23e44f440098d26 0x12da11fc88b1182 0x1a9c58480f70996 0x7d40d3831b09de) (w 0x2400a8351069e 0x342469a86950392 0x263498657069a 0x1f944108da50fcd))) (q (q (w 0x2dbc36040f79056 0x3de32480f68393 0x36fc07b834f1bc9 0x2428285250a52) (w 0x261a18657069a 0x24ec4d9864f12c9 0x349a07bc9ab1382 0x3b41e183e1869e)) (q (w 0xd3463484b70972 0x16c600484c70686 0x3dc3658b6b0d59 0x12d46c140f79b8a) (w 0x4c40078c851a56 0x172e2948525002e 0x12c2e58dbf178d 0x1a5407b88f50b46)))) (q (q (q (w 0x14142928529024a 0xd0c00484c70b62 0x261a686570d26 0x3de03580690c15) (w 0x261a1a1c0c70589 0x26ac4e089b90dae 0x14dc70589ba8b63 0x212c52087f70d8a)) (q (w 0x2ddc5a545cb9082 0x11142d885cb189e 0x254c44189508b63 0x14142d845cb9292) (w 0x494349800901aa 0xd5447f8d6c8b63 0x134304460b85e2 0xa5c2d284cb1406))) (q (q (w 0x1826375830310f6 0x23944b482291255 0x1647148879115e 0x18245308dad1b42) (w 0x35429485250b62 0x1a5409286930012 0x322429f84e28453 0x156c06382e1043e)) (q (w 0x241446689b91246 0x125a10fc89712ee 0x87c54b80490766 0x2d345358c0b1372) (w 0x214c3ff87dd0f0a 0x2ed4362884510aa 0x1ca4492421f9b66 0x1e1453c88e70352))))) (q (q (q (q (w 0xc943b888470ffe 0x25e44dd89c112ce 0x87e6d9821f176a 0x87c4d68a81189d) (w 0xd546d985a9051a 0x49434985050056 0x7a2015c4c70d2a 0x255432789710c6a)) (q (w 0x1641478e291256 0x29846968dad1b42 0x1bac2d1860b10f6 0x1a5411484c70056) (w 0x14942948693024a 0x2600480d50a0a 0x24293835301a9 0x22c0468b028013))) (q (q (w 0x259c422895c8057 0x246c386891e83d3 0x8a614d88e6843f 0x71a24bcd9d1bf1) (w 0x2f3c362453f84ae 0x52423f804c8b63 0x170a0a4c6e90b4a 0x87c49146098ac6)) (q (w 0x1b427889dc8c17 0x1ba42d2847e8c93 0x63422c855688ff 0xd341a78bdd004e) (w 0x9e28a84b902e2 0x1bb40138ceb07c1 0x130c69984b902e2 0x352013c0090a2a)))) (q (q (q (w 0x2600480270a2a 0x9e2c784670b21 0x356231845f0b19 0xf862c88b9f0b19) (w 0x2c52101c2031345 0x35ec6a146578caa 0x1a9e2cf8bd68d4b 0x16442c6827b0ca9)) (q (w 0x4401e86a48d97 0x441ea46d78026 0xc0c10c47e58026 0x79414682128fcf) (w 0xf2c4e847eb8606 0xf2e0048dd71a3e 0xee01d803d0b21 0xf844818a0d0b1d))) (q (q (w 0x54c23e83d48fdf 0x105c56d85031b7a 0x1a4c27784e90862 0x343456d89e28ff3) (w 0x1fe4098831b07aa 0xd441a78dcd0d26 0xd446df47f98012 0x2bac59747f98ff2)) (q (w 0x105456d84e69043 0x20d6004882b97d2 0x20d427781310795 0x2c521e5c7f90d26) (w 0xf2c23180d508be 0x1fe40478009069a 0x34d418d8d1a8797 0xc6e34a84e709de)))))))) (q (q (q (q (q (q (q (w 0x374241ac6431431 0x2406a84ef079e 0x16242c3846a908b 0xc6e004859f0636) (w 0x1a8418d845f096d 0xf2c3fc8d23108a 0x20d218dc34d0d26 0xd443f743cb882a)) (q (w 0xc6c004859708d7 0x2418d85971572 0x4c441089fe8637 0x11ae23580088b0f) (w 0x36434d84d10aad 0xac042847d02d2 0x57c03486950116 0x20fc20b883c8057))) (q (q (w 0x3c3e9886a88fb 0x34ca0efc9ff03be 0xac0ef847d0b0a 0x1a4c324815f092a) (w 0x24235859d0636 0x7ac12b886a8057 0x1a846ac81690022 0x11ac2ce815f0d36)) (q (w 0xae18d80090056 0x77e4c186111301 0x37a40f5c08b0fdd 0x1b2c2c3803d0722) (w 0x195a235c02b0012 0x13a41c88d9d138a 0x714349860309de 0x161c6eb859f0d2a)))) (q (q (q (w 0xccc6e6812f069a 0x7146eb84970d1a 0x180c2cf86950b0e 0x1a4c015800908d6) (w 0x370462141c58636 0xae0e280190056 0x71611985f90b9d 0x7aa0afc62f02be)) (q (w 0xd4400941eb8b2e 0x165c2c3803b03d6 0x2418d802b02be 0x440978c428077) (w 0x57c01d801915ca 0xc6c004802b0b2e 0x15dc15a874e8057 0x28cc025403b8ffe))) (q (q (w 0x16b437684cd07ee 0x7ae1e78d3282bf 0xae18d80090056 0x247c49b83e51305) (w 0x9cc13b858e8637 0x9c4136858e84ef 0x13945038d2a8667 0x21ac32282390baa)) (q (w 0x1194234858c8473 0xac23ec7ef08d7 0x14941a78dcc892f 0x7c2272c0090056) (w 0x8e42cf8235069a 0x11e45d142358d26 0x18342a3801b0b0b 0x20cc009800f110e))))) (q (q (q (q (w 0x167411a84071216 0x1a4c28a847d0472 0x8d6004802b09ca 0x8e411a83cb0021) (w 0x1394349802b0012 0x125a11ac02b0a52 0x14a400482350b2e 0x8d61a9802b8056)) (q (w 0x30c211cc6370b25 0x32ca1e5c1e705ea 0x11ac41544078c8a 0x165c11c447d8012) (w 0x125e3ff8a788473 0x106c621806b10e1 0x177c4de44e58b56 0xf3c2c645479362))) (q (q (w 0x4b60968c428b0f 0x16264a483251355 0x164e14981c10435 0x2e5a324c679136d) (w 0xb7c4b1465788f2 0x1a360bd88388cf3 0x25ca2c4c58912dd 0x1a6e4dc894d064a)) (q (w 0x176c42488191169 0x103404281328ff3 0xc045fb413380d6 0x117c1c88c42881b) (w 0x23420a8d3688bf 0x20ae5b98a929043 0x2df222fc45f09dd 0x15742a248358b42)))) (q (q (q (w 0xe7c44a8d029073 0x20fe2cf8406907b 0x1c921f9cd2107e5 0xecc5c74845877e) (w 0x211600b884490e3 0x9a43cc3a51309 0xa0c330402783c6 0x76c5df42838bba)) (q (w 0x1ca40d081f68bbb 0x222e3238b8c9107 0x177244ac1a503e1 0x3c3f245dd8c36) (w 0x5b422f8a3c8c37 0x3b4673445f82e2 0xd6c1ae861a8fcb 0x2ddc4a448978a4e))) (q (q (w 0x78c2d948af9356 0x3a42ca87490b1a 0x1d2625b8a3d09aa 0x149c1ad845f1969) (w 0x239c67b8b8c91cf 0x225a485c3530a4e 0x222e293890b1116 0xf3c4c28d5b1351)) (q (w 0x26c444589bd0786 0x20f43b1490b91ce 0x5846818d551b0a 0x5ec2a0853b08ee) (w 0x13a42818137190e 0x2dc49082250442 0x13242e286150146 0x1d242ae8b5f0e4a)))))) (q (q (q (q (q (w 0x25d448088c91126 0xfec25b8a3d0886 0x176c67b83590826 0x206442387dd0ffe) (w 0x2dec42587f71092 0x10240468b99136e 0x239c1a9890b10a2 0x267c4de89b10a4e)) (q (w 0x1fe45bd40b79116 0xfec05b89a90c92 0xd4c4d8890b10a2 0x173205bc88b137a) (w 0x208409485031836 0x191c20a8a6f13aa 0x104e1708a9a8253 0x2dc1a9812919f5))) (q (q (w 0x106a05bc5271116 0x310c69b800f0266 0x2a340098011001e 0x8d4004835b0a4e) (w 0xd7405b86d9016e 0x2dc2938009174a 0x1b32094c6dd016f 0x1f2409f41338c9a)) (q (w 0xd8c580413f8eea 0x33dc51e84ef098a 0x186c50684631b96 0x146409486cd08be) (w 0x1a0222fc35b016e 0x225a23bc5f910ce 0x2dc28c81291a2e 0x56c16940b788be)))) (q (q (q (w 0x56e3088b5e8253 0x64c13082490ec9 0x14944e983ec8327 0x986349800908fa) (w 0x2b2c25d88711311 0x20fc1e383ec88bf 0x117c0768d2707c2 0x8a449287bd04c2)) (q (w 0x268c5bb88470f0a 0x21ec4dd89c1064a 0x1a4c09283cb12ce 0x1bb4004802b12f2) (w 0x186a130c3030d52 0x35f222fc4b901da 0x32466a447d81d2 0x6d438380c30182))) (q (q (w 0x149e24d89968a33 0x150622e84690aad 0x17161a08d8d00dd 0xfdc1fa8189086a) (w 0x10d6180804917ca 0x23c045828d1a75 0x86416c81f68bb7 0xa3410c45db8bb6)) (q (w 0x1174545461b83ca 0x5c469383c507ee 0xc0402485a10c36 0xa442ed445d8992) (w 0x176e05983a900de 0x2b0400883c31909 0xfd2324c019037a 0x192405985db077e))))) (q (q (q (q (w 0x1324180804901a6 0x12d41ea40b388ba 0x1ca40de80e9077e 0xf562648435051a) (w 0x10d41ea83c31a4d 0x2ce07684c90166 0x231a002c0b70009 0x6f43c68d2719de)) (q (w 0xfd604d806e87ab 0x26dc4d489e71361 0x10b422b841c886b 0x319a1f4c3e90726) (w 0x7da20ec30101a6 0x1bc0e0809b138a 0xfa41f883a90682 0x140248019077e))) (q (q (w 0x3bc22e80b30b52 0xe20e0c4c9083a 0x12430181c107aa 0x3b407485a70602) (w 0x132405985a908ba 0xd6c6778d268383 0xe41d48bf287ab 0xc74119823b00de)) (q (w 0x349c1b683c30662 0xea42078dfa87d3 0x26c0de806f0072 0xfa414682790422) (w 0x3bc180804907aa 0x14264841d026a 0x3a422e80b30b52 0xe634b81c101da)))) (q (q (q (w 0x2ce0de878d0021 0x2cc70680390975 0x124180810b019e 0x3a601c840d030a) (w 0x16842d4852d118d 0x1240748bf90b4e 0xe455e40e98d2e 0xefc6f3413581d2)) (q (w 0x3a409a80b3097a 0x42c20680cf030a 0xe601c83010092 0xc0402488830431) (w 0xe626480388167 0x364447f84c91935 0x3a602483010c36 0x86410b8291038d))) (q (q (w 0x6f606a841a826b 0x240a0e0c59f0795 0x30ac16d85210a3a 0xed41db89cc8433) (w 0xefe1bb8ad48753 0x17941e5c6931381 0x6dc4f084aa87ab 0x15e434585610abe)) (q (w 0x27040a385e50ae2 0x234444d89bb0d26 0x33243ee87ff1212 0x1a2c253414787a6) (w 0xfa43ff8a2287d3 0xfa63ee83d31992 0x9842658c6f1249 0x1694253849b132e))))))) (q (q (q (q (w 0x51c1f481b5127a 0x51e1e98cc90fba 0x26fa1f4c5e711f5 0x141c4ac4147828e) (w 0x35a4360440f92b6 0x23dc081441d9382 0x148426184b888bb 0xcce1998ad88bb7)) (q (w 0x263a30dc3a5130d 0x2702324c9950bbe 0x257c4b24725916e 0x270428389948e53) (w 0x1ab44e38c5a8e93 0x210c22784048ecb 0xe00180a709be 0x1eb2053c0a919c5))) (q (q (w 0x29c06582b319b2 0x10ac38b86ff0e6a 0x1ab4253824d0286 0x29ac524849b0d62) (w 0x23b405b8908814f 0x1bb42668a328153 0xffc31185c08857 0x188e62a859089bf)) (q (w 0x1cd61d28c271329 0xe9423c8a4711a5 0xf840b984ba8f1b 0x16743fcc4b708d6) (w 0x20f62638821878e 0x214625a817307c1 0x219e30d819d1329 0x220e03482331a95)))) (q (q (w 0x32fa445c49107e1 0x2d4a44bc4cd0b46 0x4c008800f05e2 0x2b442cb86a4916f) (w 0x1e044ec8bfb03aa 0x1a4c41981b51456 0x1f3465b82df007a 0x325c009800f0022)) (w 0x6a5916e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,104584258725185665296932883),(2,136355080093915),(3,15089733908562725355524),(4,16711991515),(5,32644797429122588878479401),(6,99135717566478937183559705),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,180876240035876),(15,684577933243072517),(19,1044962121035882659),(20,93091900048575592447320089),(21,139654688628923),(22,328791913211961369),(27,106663500726409),(28,110513066680473),(29,127243427452557489923858453),(30,109414427410578),(33,145138219417609),(34,145140366901257),(35,145140367032329),(37,11275534473),(38,13423018121),(39,13423149193),(44,1144037462735388731),(46,15089778950057228369924),(47,139104127639741),(48,68726725337161),(49,98966986522773),(50,120411020058774),(51,945824576950983505908705918982),(55,13691617436),(61,1080956278068961333),(62,14942214005766452543494),(63,4612194981813821022249),(64,27985281092),(65,1071986469458370723),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,9187518980837935972488),(77,815246651652620424),(78,56494482003035619495869103614877286404),(79,11476992165),(80,37783101133395034013868073),(82,1252017190694215701),(83,1032479775053285625779720339460),(84,8456454161),(85,89620667891861),(86,1270064574820999191),(88,127242468005662085500534803),(89,574473698879455158262861996185),(90,10403119253),(91,2089179),(94,210015244525659),(97,3025594821651047194644),(98,208915598319661),(101,10182836931263069331474),(106,127558852665547),(107,98966516703378),(108,98966516727957),(113,1252017190694215698),(114,208915598368813),(115,873787398823288983),(116,72846340961476386118508697),(117,1085496717511090332),(120,106663500832919),(123,138554573168797),(125,123159329726664),(126,572019282264440900),(128,84626873656075871471214600),(144,856739739813442738857416294421),(146,2039860),(148,11437233557518980227103),(150,70730351788226114873450643),(153,1153061707843354799),(154,70124486750208470048587912),(157,309516142354695028601933316100),(159,539067419000905798761328439263165797466151),(162,1396148323836420118),(163,1896155089556021301),(164,9187564039926034366633),(166,65288783471741156182868104),(167,633901471333126024188046803120),(170,56630352355378),(173,1630372891680661578),(174,210015244001311),(175,9187523507529925075142),(177,115463853326510728799469599),(178,123156108107928),(179,9335137999664952705249),(181,534846318811117921241675260040),(183,1139543212648267995),(190,1585320401456832537),(191,1297054836638056472),(192,1297089471455674396),(193,8389492804),(199,1008927823371681944),(201,459394102711345189),(204,1342104577746755623),(206,22817759300),(207,13208440770558865891363),(209,1062978718233215141),(213,1080933733517140009),(216,1531283802192912404),(220,10773132750418941878306),(222,8634121188616904990914),(223,71335294173754012357468323),(224,136904701305001),(225,94569275629730),(226,1085498367852109997),(227,98967590576290),(228,572025879535534140),(233,1612358492499599401),(235,1612350795918204963),(238,10847144907794660253730),(239,8855491107653075984456),(244,9372081028507381448758),(245,1121523315909574863),(246,127007083389081),(247,8523395661787611512982),(248,819750800968704162),(249,972878135564640404),(250,1035927981531660455),(251,1035927981531652258),(254,1603350193733214249),(255,127008694321353),(256,1053954476615459010),(257,9372026982012914884704),(261,5192893576766296567811674495852569),(263,74962256325246107747139769),(268,8302007711856162185366),(271,8855473066866287550488),(276,1387141674270367769),(278,8707782039930974535836),(282,16711901371),(283,8781713157804248031390),(284,77078208564475834859372702),(287,579387977797812130688010534940),(289,1342104578082299938),(290,2535581008154745378435267364438020),(295,9445818436615929176224),(296,38387453497865138430500917),(297,130857655943341),(301,71335294173751263377039523),(304,76775977069033184520642686),(307,1342130966160039973),(308,77380144848943669944123561),(315,127558852403371),(320,1013432523383169186),(321,13577312605488443400233),(322,1369121227842879528),(323,33852800861986789043453958),(324,1369155862660481064),(332,1080961229026328744),(340,9445854489604351402137),(350,1873528235003101222),(362,11437233557519181594646),(392,37782916823580283876319273),(393,23623114769),(394,1333096279584350225),(396,8892389113150460780705),(397,72542928631195542101835829),(400,1477290636524396551),(403,37783101309035419548426281),(409,9445818460808339390639),(413,112162871140533),(414,15385025941027131113508),(416,13691756725),(417,11363464594523139899417),(421,1135019818724311220),(439,1080992568865448047),(441,13171889559833364226146),(449,1486237360290619461),(451,1468225710895726663),(452,127008694149215),(453,1008908583192756275),(455,1135006073419169829),(460,195717969240100),(461,13577312605487772573765),(465,1603340847549096009),(468,17115291237433247915540746219387142148),(469,8892393620048757522607),(470,13423386818),(471,13691822274),(472,102266796671027),(476,8154307658476785270941),(477,1468216364308684866),(478,1468229558850871362),(479,1157562005714051208),(485,139654687867004),(488,1035941177416278210),(490,1144051203006406765),(493,6815701749346197538292087801585689),(496,1044962120969011358),(497,122059818082454),(498,369335305175900185),(499,819738698890780713),(500,14315182367881767813124),(502,9372081028507650031742),(503,576943232097481940411245297800),(505,72544109475045882166034568),(506,7527086826525925015688),(515,1058473471284469929),(518,7969898756287098986646),(519,8265123229804727623734),(521,37781145719973126774923284),(526,115461787854225586451701854),(528,14315177857138872139851),(529,1486240109874995269),(532,10920724722354997215240),(533,136904298799273),(538,13208985781440727531558),(546,9372081028507381792864),(547,13208364209366475874383),(548,38387564223372725196677199),(549,210015244394575),(558,12580931677442910879752),(559,999917878357901465),(565,127558852796623),(567,58487999441022645152368058965877112836),(568,1153061708514443471),(571,9445818464107142906029),(573,1878059875398467634),(574,8781690601870007148695),(575,1121528813467279513),(585,1008921229322191048),(586,1080978823360118984),(587,1896084170183860260),(588,1080987069898670280),(594,633897843965317322347101356192),(623,109411771653785653128945743),(625,881445952768588336074682662918),(626,70730351788226114873671831),(638,139103322218668),(649,1333096279584350215),(652,111625245496812050555611237727774586224644),(657,1148557009375469775),(659,139652607492179),(661,60453153926215184473866293),(666,1474612),(671,130304208838818),(672,9445809449759787311264),(674,1860040527677186101),(675,138555110015085),(679,1153058409375531161),(690,1121528813467713737),(691,231454378844210),(692,12101392913613734617113),(706,4612194985665668849737),(707,130857454854351),(708,9298194943330571042877),(713,72846340749793457857699976),(725,999919527357005975),(726,136904768757913),(727,8389533769),(728,572025879401316412),(734,139104395952301),(735,123707340300424),(738,7527100343922078220436),(741,9372081028507381432372),(749,136904298455190),(750,1612350795918270511),(756,1603343596663513133),(761,13245203628476823126052),(769,138554573168874),(770,136905304801392),(772,13355938164705535516714),(773,9298240003514221715480),(781,138551887888453),(785,72241878051664672209567906),(798,77380661380311125581226160),(799,14351972229807048187922),(804,1135035763588440154),(807,4685954936510895005737),(808,140754603040999),(809,1116991667460038697),(811,13577366650333441040457),(814,13134410574043881480212),(819,202317723713553),(821,1058449279075852442),(822,72846599242925462586622112),(824,9445746397715199762592),(826,68726725369929),(827,1022656044101540738214270124036),(828,1116992766971650089),(829,9445746379021354344601),(830,8892344074404938457247),(838,18777313034753681551416683047986184196),(840,237501088940082),(845,9298239979326844829757),(846,8892402629997261234345),(847,72845197051658138817970329),(849,633898146602654643219580125360),(850,616566984945647481875353288757),(851,1121523314097250473),(859,1751943140833026114),(869,76775645036654204835971270),(872,1148557009375445199),(875,8560329694976530432146),(879,138665908974841367788668502024),(888,14351864145614343290884),(889,113812943855769),(890,14499438098204019703812),(891,119988322814695694584037380),(892,14647012050793696116740),(893,123709957939398),(894,14942159955973048942596),(895,14794631044877875544068),(896,15089787958356128956422),(897,27985420396),(898,1914091971288031279),(899,53881573244964),(900,126941897023481972852744242),(901,3547433),(902,69827377897575),(904,1076488967493869762),(905,3252489),(906,3318025),(907,14315015698961427202052),(908,14499483139698522718212),(909,14610163604140780027908),(910,106663500783767),(911,14942204997467551956996),(912,1950087777454571539),(913,14351918195407746891782),(914,1144052859521712237),(915,14610172612439680614406),(916,1135035761172521014),(917,124825206662251983023669283),(918,9445818436615727816864),(919,130869835760325128897200163),(920,127243058301481241373081635),(921,3252501),(922,1135026960448831561),(924,3252503),(925,2547993),(927,3449113),(928,3514649),(929,3547417),(930,3186971),(931,3219739),(932,9372081016405639307359),(934,233103042428978),(935,231453774987314),(936,11363433067675876884505),(938,188180185373013794954013704196),(939,235302065684530),(940,3514715),(941,3547451),(942,3383643),(943,1071984270166646959),(944,3219749),(945,1541591888941272553707278082113540),(946,563009331613048873),(948,13691822243),(950,3449129),(951,55617229322867031479206024),(952,25502392433),(953,3219755),(955,563003834994483253),(957,1144042955796766823),(961,3416373),(962,3449141),(965,3547445),(966,4169446099149700538393),(968,3449143),(970,3547447),(973,3383611),(974,3416379),(977,3416411),(978,3219773),(979,188185324230183448801647394820),(981,1085497268340842698),(982,229254751731762),(983,3219787),(984,3187015),(986,3252551),(990,3449161),(991,3481929),(992,3514697),(994,3187019),(995,136904701624521),(997,3318091),(1001,15906611389),(1003,99141657449598617896943640),(1005,2892117),(1006,3449173),(1008,187473309950002),(1010,122059280867481),(1011,9187523480589272662152),(1013,9187523510826245103780),(1014,1711436585461309493),(1015,127558852657310),(1019,3514721),(1020,127558852739270),(1022,3416421),(1023,3449189),(1024,136905372541112),(1027,33249260510078235318992904),(1029,9445746397716005126301),(1030,4685936919366223913033),(1033,3383659),(1034,3416427),(1036,3481963),(1038,3969705527225974416872624966460180702058037252),(1039,3187055),(1040,136904701575369),(1044,3481969),(1045,209463877877798),(1046,227055728476210),(1047,53881573244978),(1048,1139543212849496237),(1049,1135020367473262716),(1050,8781690621113876734121),(1051,186922480082973),(1052,1860045475479511093),(1053,11363757331797856657449),(1054,16711999689),(1055,1121525515335098537),(1057,190221820583962),(1058,999909631282561182),(1062,3121433),(1063,572019282465882192),(1064,1044962122109927575),(1070,128651249950725),(1071,500914421684394360923036200985188322295812),(1072,4612194957624632320041),(1073,4685968444013859700768),(1074,13208364209366475989071),(1075,1531362426402439292),(1077,1062978720179380399),(1078,8892344074404938490016),(1079,210015244607591),(1080,1477290086768582729),(1081,11437233557518980210713),(1082,1148554810352296158),(1083,441397847016226841),(1084,16644636741),(1085,136905372663977),(1087,1121528813467541688),(1088,77380587593332631518388400),(1089,1139541563380555949),(1090,199567937781810),(1091,927851486079336520),(1092,1387139475112747028),(1093,72846082639502610794053768),(1094,9408713264989821378611),(1096,1121528812863561912),(1098,819750801170038951),(1099,9187564039926101622920),(1100,180333329285137),(1102,20855925909872747059740678),(1104,93997598262078939068661795),(1106,131957099831405),(1108,195720318378052),(1110,1603407919570575428),(1111,14020660529581274218555),(1112,123709756735686),(1114,13355951675504417628234),(1115,1121509569195262110),(1117,1612358492768493606),(1119,118760276246674),(1121,1085498367583789254),(1123,1144052860462170342),(1125,1085498367852232860),(1127,8892402629444485013660),(1129,195720653922377),(1131,1711436585125765173),(1133,1720444883556900943),(1135,68727060840521),(1137,2008146733667377299257221061853188),(1141,1585336894333083728),(1143,981897980142665818),(1145,486442641329258546),(1146,136905372541081),(1151,113261375971486),(1153,13825794206),(1155,140204444532860),(1249,118760544854169),(1251,3121509),(1252,68727060709449),(1253,14462598659850004201478),(1254,1582191371073917402547305542893572),(1255,2089281327771555914135819929124868),(1257,127008492945609),(1259,139104127639708),(1260,3383607),(1261,1148547113099509926),(1263,29621376075438294430982169),(1266,1531268958182088729),(1269,9372081028504428011578),(1270,110514207400086),(1271,1071985916615409820),(1272,139103053766828),(1273,441402795825184788),(1274,16644915299),(1275,11437445227251558137897),(1276,1008898681950609445),(1277,3481957),(1278,486442641933279282),(1280,3481959),(1281,633898146676441619514552549552),(1282,33249408106535627784601638),(1284,1630363545428901930),(1285,9187564045975026213039),(1286,16040648862),(1287,127007083274406),(1288,1630371791967707210),(1289,1085496718316355754),(1290,1121523314097201315),(1291,1630365194897940522),(1293,14832672962),(1294,1769969080590188548),(1295,8781695141206379839646),(1296,9445854494552153727129),(1297,195719647010852),(1298,3383655),(1299,1121527164602491046),(1300,255045269358160792482652389396),(1302,12064521930267762491398),(1303,126456052408487),(1304,4685968444563615531058),(1305,1153058408301666473),(1306,9445818456959310561487),(1307,1391645274166149162),(1308,195719982514212),(1309,13208364209366475857993),(1311,101167351906343),(1312,3383679),(1313,2924853),(1314,3137865),(1316,3416405),(1317,22079488068),(1318,24785488329540690105483284),(1319,4612095878432830169113),(1320,3025518258807913087001),(1321,187473981096004),(1322,196268329041940),(1323,3514709),(1324,235850747641876),(1325,16980213949),(1326,9187564043772244574344),(1327,1085496718383702182),(1329,14496292887),(1330,33249260510079333622497321),(1331,1040432681274646678),(1332,37782547794123217376264218),(1333,3416445),(1334,1711436585461260333),(1335,129207314800794),(1336,169881123831858),(1337,4685981960860928294960),(1338,27717001310),(1339,20737679454),(1340,1603350194404778020),(1341,119860459299015),(1342,8519572712786697987837128723267588),(1343,139104396091548),(1344,25569517662),(1345,123709756735638),(1346,7379517353343062786102),(1347,3137877),(1348,59380205314121),(1349,130857454854345),(1350,1153061707843354831),(1351,9298280541961470312472),(1352,1612358493171146790),(1353,196819494158374),(1354,196819964190790),(1355,1612358493171146822),(1356,3121493),(1357,4611956265194912890900),(1358,4685914399168258334775),(1359,23891599365),(1360,986394981894971547),(1361,1139540463198109884),(1362,4611956265194912890916),(1363,1071986469458272429),(1364,1720444883556876367),(1365,28186746993),(1366,69827377856606),(1367,495455339551465542),(1368,69827377897566),(1369,127006881472551),(1370,227057674862686),(1371,139651869786294),(1372,132506722296015),(1373,9187491977381039751304),(1375,1013428677307342998),(1377,927843789497942074),(1378,4685936917166395187255),(1379,77380144848956314797605033),(1380,227065191194718),(1381,127007083143318),(1382,76774169053898738519490610),(1383,195735887355940),(1384,1035941175671111782),(1385,77380144799411770624311449),(1387,84627500836372126210662420),(1389,1135039063399334109),(1390,8892375605650046607528),(1391,1067481769648562348),(1392,140754602934471),(1393,1139534415682797725),(1395,70126220762173494508462216),(1396,1603343596931948585),(1398,69827377873004),(1399,69827377872956),(1400,136355617038435),(1401,1663173),(1402,57491281268285435705404506314727538692),(1403,23958536260),(1404,59380540784713),(1405,1071983718196175011),(1406,23958888556),(1407,14020606462196490150000),(1408,100065961246871),(1410,25502392427),(1411,12544605724220924248118),(1412,126457461932231),(1413,130857387499689),(1414,508967238213836873),(1415,1765453939715137602),(1416,7343049350197241128486661276581930),(1417,4868238872977289136348878684438548),(1419,4685968421471253839910),(1420,1896069324696117301),(1421,9445579743086698168480),(1422,4612122919273658540085),(1423,13577366650332568428592),(1424,13577312605488510935113),(1425,187475122028604),(1426,209464213651492),(1427,1612358492768493638),(1428,486442641329111076),(1429,210563725279268),(1430,486442641329299476),(1432,945879890288338208386951086135),(1433,12544920960799798345781),(1434,1044962120432017571),(1435,1071983718196240547),(1436,9335137999664952508592),(1437,1720444884228071518),(1438,22817759305),(1439,102266125508775),(1440,486445388296265769),(1441,25502916733),(1442,1860040527677153333),(1443,1612349146650828835),(1444,132507057873052),(1445,9372026955617991974970),(1446,3449191),(1447,197370860888167),(1448,1612349146650714147),(1450,33249260510079333622521897),(1451,132506654728361),(1452,1585329197751713865),(1453,13208364209366475661353),(1454,11363446580124630417433),(1455,1630365194897940554),(1456,441397847418904601),(1457,1603340847884443689),(1458,1612398075589779559),(1459,136905171460297),(1460,8707921659766498492578),(1462,572025879535648862),(1464,628946084214071732561180844234),(1466,569483248557709473859642834972),(1467,208915598368821),(1468,28186746940),(1469,208915598811243),(1471,23575750731575332442406918),(1472,1896077572711030825),(1473,1387141124380196893),(1474,1071984270166532259),(1475,2089281327771039405301756061679620),(1476,122060287697055),(1477,4685981958111276711986),(1479,1477242806694649926),(1480,22817611796),(1481,1603350194404778057),(1482,8523395668385687912600),(1483,1657393389933281360),(1485,1414163272303042586),(1486,140204444598494),(1488,24764194929),(1489,563012083211141200),(1491,1148557009912447198),(1492,210563859537958),(1493,1153054011597389999),(1494,32644797429120939409686569),(1495,15705358435),(1496,14899789983),(1497,229253677752355),(1499,53881573285924),(1500,441397848358428713),(1501,1153058407294886057),(1502,231452701007907),(1504,8892402627797768020144),(1505,1121509569195131033),(1506,14497136735),(1508,1720444883825385566),(1509,1153058407294894249),(1510,127558852591727),(1512,1153058407294771353),(1513,12080865429),(1514,486447589735604274),(1516,103915929796773),(1517,210015244525599),(1519,208915598319645),(1520,1040440927007817886),(1521,77380144799411771899748512),(1522,65289410679062857581273236),(1523,8892344056810403340448),(1524,1062978720179642575),(1525,9445818463007429746864),(1526,9445818460807802511536),(1527,9445579743636118282393),(1528,130857387548838),(1530,8892393622246505341086),(1532,8560293671679284551816),(1533,1396148323836420134),(1534,14499618266382263214146),(1535,130857387499686),(1536,195718640074773),(1537,11363446580124630458393),(1538,4058747612061388652585),(1539,22817685581),(1540,127008492822678),(1542,210563054059570),(1544,421968579602571825396126138426734550319110),(1545,4605253625684767295239665535438140985753780228),(1546,1878054926186668085),(1547,8855491124149307170868),(1548,1008921229187940551),(1550,4685954936513512489010),(1551,572017632728563750),(1552,13208440772759499759657),(1553,11363460092572981370921),(1554,1585320401457225801),(1556,140204645662844),(1557,122060287697049),(1558,9371954918371161071799),(1559,9445818464107209818285),(1560,1044962119492493478),(1561,11363464594523139940377),(1562,14647124667723489001476),(1563,756688303839051797),(1564,3121467),(1565,106394327247843223942012952),(1566,1715924790650994720),(1567,1751945887061426180),(1568,210015244656687),(1570,4169446090902021226537),(1571,16980328538),(1572,1612398076529352807),(1573,25502392397),(1574,210015244656743),(1576,20737679470),(1577,9445854482455311220889),(1579,1085496718383702214),(1580,1720568580225638479),(1581,1603340845535633449),(1582,1657386792662081613),(1583,130857387450534),(1584,12101424440460393652249),(1585,927837191354384408),(1586,1387141124581662749),(1587,65289410679062857379946644),(1589,9187523498183606435976),(1590,11437233557518980210715),(1591,186921876103193),(1592,195720318099492),(1593,4169459615997574783049),(1594,229256563482677),(1595,22817759252),(1596,17114800353),(1597,15348663916668605882418),(1598,187473309876274),(1599,13135162773049664143456),(1600,8892344074404938457248),(1601,9335137998565172445353),(1602,8560262138234951712904),(1604,229254751510547),(1605,1769960285570908164),(1606,1715930838233284644),(1607,132507124949193),(1608,180324806475784),(1609,131400163369068),(1610,9372026982009962094644),(1611,927841590474686518),(1612,562982392772861993),(1613,972878685253345416),(1614,1603350193397932105),(1615,31132533349958230368206889),(1616,4169446102448839639090),(1617,633897843965326331745379377305),(1618,22817447955),(1619,1715923141182242890),(1620,208915598368797),(1621,572025879535247413),(1622,170980635459634),(1623,1117021365884412015),(1624,9445818463007429755053),(1626,136353267695774),(1627,927837192025522216),(1628,1720444883959636011),(1629,1144051209583525947),(1630,4686035998008068759605),(1632,186923084062745),(1633,9187478468234713809078),(1634,927840490963058740),(1635,1053941277240696884),(1636,139651399532613),(1637,170849024859902946555495235588),(1638,117572721930475793989894150),(1639,837768498012176421),(1640,9187491959788853690504),(1641,8892344075504450142361),(1643,328791913279070233),(1644,1751954682080706564),(1645,186924291891220),(1646,13356357002219727183975),(1647,229255489929266),(1648,132506923622601),(1649,229256563671090),(1650,3137883),(1652,34156102471260893585268777),(1653,122060287893705),(1654,1062978718233223331),(1656,9298167941526633947290),(1657,9445818464107210014889),(1658,107605761446326966176481300),(1660,1076474123549687954),(1662,14020606488585172320381),(1663,68727060840516),(1664,14462751801482010001480),(1665,195721459228708),(1667,1585320401456848921),(1669,3984938117769621577753),(1671,210015244574767),(1672,9298059832042410147964),(1673,328793012924915737),(1674,70124486750212318741995656),(1676,94569275646117),(1678,140754603040975),(1680,131956429430987),(1682,195720318345284),(1683,113261375897751),(1684,99140772681492845214572614),(1685,103366643802266),(1687,1080966173539803194),(1694,563009333626552370),(1695,1396148323769171990),(1699,11363442076525003046937),(1700,28455198830),(1701,1139541563380416668),(1702,27918327918),(1703,122608902529182),(1704,130857454854367),(1705,120407194763411),(1707,8389484612),(1708,633897843965326329546490314912),(1709,68726658228297),(1710,93096586089093694495883300),(1711,255040736181485135105280311300),(1712,145655974592827369775372087065332959723524),(1713,1135039063399309484),(1714,13691756731),(1715,9335137998565105336489),(1716,9372081028500267327591),(1717,15503777975),(1719,13825925301),(1720,122059079737491),(1721,136351656140851),(1722,6896207452681233808441435662368772),(1723,126456052375714),(1724,132506654793897),(1727,127006948999314),(1728,127007083389097),(1730,563009331009069082),(1731,1071983718196240535),(1732,140202699243687),(1733,100066833784994),(1739,8892402629446632571036),(1743,8707709974640019710116),(1745,13825851543),(1747,107603032057855374236033092),(1748,1612349146919657510),(1753,628949711139082007739427618984),(1754,8892402629996791333040),(1755,8855274923878597517424),(1756,9372063014105919160488),(1757,130857723322543),(1758,15839617199),(1761,11585672273263847768090),(1762,138554573144173),(1763,13577366650333441122352),(1767,76775645045663053291045066),(1768,1121518366294982811),(1769,9372081028500267327595),(1770,129758144315567),(1772,1139543212715376827),(1773,9445818463006825767088),(1774,76171182126842490121085052),(1775,138554169589859),(1777,9372026984762365960366),(1779,999917877552496786),(1786,1085491220154286233),(1787,16644686011),(1793,11544002637),(1794,1414199006430928938),(1796,13356357000570459742306),(1800,1603350194001715241),(1802,9445818456959444811977),(1803,1085491220154228889),(1806,196819494387719),(1808,9445818464107142709421),(1810,110514274754741),(1815,8389410893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225c29884c71bcd 0x4c007803d006e 0x1f36352802b0022 0x318c18284cb0299) (w 0xab401b8d2707ca 0xac477849b196e 0x44009800f0d4a 0x29720a6c7cd110e)) (q (w 0x53409246a58b4a 0x4400780370d4a 0x33120a6c8ff0026 0xe94417888d0d2a) (w 0x221c05b88ef0936 0x44007855b0b46 0x53411c8ad10026 0x22362638c848f9b))) (q (q (w 0x126c4468155110d 0x1f3434a8cc50536 0x2dc11c88ef15a2 0x3c01e8037029a) (w 0x22dc64b80110026 0x3c00888be806f 0x3c36b403d8026 0x1a4c4e48832829b)) (q (w 0x53400488ef0936 0x4c00780370036 0xf426388870022 0x2f02007c03d0d42) (w 0x32d2008c2970b4e 0x13242064013801e 0xde24d8a508037 0x17ec27b816f16e1)))) (q (q (q (w 0x114c2c1403d8822 0x3a0a6caa90c52 0xd6c68e800f86ba 0x1f6c59e42398db2) (w 0x17ee52080bc8b07 0x245236bc0bd1375 0xdac00947cd874a 0x247c5e8893686d7)) (q (w 0x1bb435447db9306 0x165c2cf807a9067 0xcc16a88aa910f 0x14b4009488d8062) (w 0x2cfc2ea48978a5e 0x22fe24d8d3c916f 0x2c5a473ca630289 0x23be30685910396))) (q (q (w 0x64036843d16d1 0x26f40e489be91ef 0xf161e288c291f7 0x94c07589d71ac5) (w 0x139c0a5864317d2 0x230e53784150a4a 0x4a140c281097d 0x12e247fc63b0c72)) (q (w 0x132c07784bb185a 0xc1426586a89217 0x79c2cd8a5e92bf 0x274621685cc938b) (w 0x17de31785f70d06 0x4a2e4c5c90b19 0x2160428089010e 0x21e2cd82970425))))) (q (q (q (q (w 0x2ec2044c611136d 0xf1c26a49d582ea 0x1b2a4eec4bf0972 0x1b2e6bf858d19f2) (w 0x4a4f0c3510025 0x25ea4f1c6430c8a 0x126c4f3c9910e6a 0x26445918c7693d3)) (q (w 0x141c54049ff9372 0x10cc53d85c8940f 0x190445b89da8b93 0x276e23583e0916f) (w 0x214625d8851096d 0xf3450cc4b70a3a 0x28f61ad80129457 0x1bbc4054a4786ba))) (q (q (w 0x297665386ac9017 0x31da11dc23b0639 0x26aa530c6ad1532 0xa6c6a3441d883a) (w 0x29be2838b6c94c7 0x55255ec29b10ed 0x2cf44c14ac18536 0x288c15a84ac95a3)) (q (w 0xad63ff87dd0e9e 0x25fa39ac7351321 0x2b564c189870e1a 0x90a4f3c50713cd) (w 0x17645398a1715ea 0x1be43ba87c9080a 0x136c33380af089a 0x1e8c40a88291086)))) (q (q (q (w 0x1b040cd885310ae 0x185c54b874f1c3a 0x945a6849b1522 0x2be2ad839f074e) (w 0xd940cdc1750025 0x190c5f842438d9a 0x173c23185d286cb 0xa8c6568bfa88c7)) (q (w 0x18d431989e08ccf 0x1bd41ce871894e7 0x1864223865e873b 0x18cc31a8012888f) (w 0xdf413782988c33 0x346068808484df 0xdaa14ccce509b9 0xd14551436b86d2))) (q (q (w 0x14ec3468536868b 0x188e311858c8a6f 0x197e0c684cf0ab1 0x93a346c2bb0955) (w 0x13142ac424f868e 0x93e12784fc95b3 0x24d2572c70d1265 0x1bbc1be4aeb8bbe)) (q (w 0xd740094af5831a 0x1f428884229607 0x113c11387790f96 0x1f2e2348850889f) (w 0x131c2ce83c70f8e 0x9ec136868090a3 0x25bc57c896884db 0x2e605c8084962b)))))) (q (q (q (q (q (w 0x1962291c52306d5 0x245a591c08d0116 0x25ec49789451a26 0x2d4e14a86a2965f) (w 0x255a5b5cb2f12b1 0x24fc494891107ca 0x61430c8b389223 0x13fc2de4b3986f6)) (q (w 0x2d722dec06d00d2 0xf9448d4a439486 0x296a4a4c9491266 0x25244bf4b6f89f6) (w 0x27964f2890c9293 0x35825b8c29d0ead 0x36246f14b7387fe 0x244c660894096fb))) (q (q (w 0x2345ca4b8d92d6 0x283a5becb7d0caa 0x1f846604a0f83c6 0x2e5614d80368fc3) (w 0x12a425380c70f99 0x11c629684709733 0x261c4a883e51275 0x182e3058924973f)) (q (w 0x2340c385211ab1 0x2e7e5cf8922974b 0x259a5d8c3e51261 0x2ed64cb8925172a) (w 0x1d92528c29b14a1 0x147c36647658bca 0x1d961d28764977f 0x26ec4e089c91311)))) (q (q (q (w 0x7d613c81f49783 0x2a3409983670025 0x9e61e6858c8267 0x24944c4878d1279) (w 0xd9e4da89bb1346 0x63e1be8169031d 0x1954138804d0fcd 0x167c01381e30b1e)) (q (w 0x28541e380b70012 0x2df2013c009010a 0x9e4353859103ce 0x2dc00c859f1afe) (w 0x4b2013c009004e 0x330a096c017011a 0x14a409640d581aa 0x2f8423580d4825b))) (q (q (w 0x35600a812d0026 0x241e78c930b19 0x1a4c1f68ddd1b8a 0x70406a412d816e) (w 0xa3401380090b3e 0x86c67881c684e3 0x7ac6b88dd1009a 0x1a4c29283cf0f8e)) (q (w 0x5434a80090b3e 0x19561388303004e 0x1a406c8d530fdd 0x1a54004859f038e) (w 0x14a43e34015802a 0x86c3f5804d0026 0xc0c1388655002a 0x5601380090b3e))))) (q (q (q (q (w 0x14a42c58dd109d1 0x1340098a030d4a 0x130c2638ab9029e 0x1bac181887b0b3e) (w 0x245ab81c1052e 0x2a2a00ac693002a 0x354365402790a2 0x163c1d681e303ca)) (q (w 0x132c43d80b704f2 0x167c00a80270382 0xf3427240d58012 0x141425b84b9025a) (w 0x377406a860d16da 0x98443d8dc5004e 0xac34985ad0996 0x54004859f016e))) (q (q (w 0x2a0c0f584e481ab 0x19206cc5151456 0x1a8a032c4cb01da 0x4b629f81c700da) (w 0x33040a7c5fb0fb1 0x7960048991038f 0x7ae48f89bb004e 0x242138ca750fb1)) (q (w 0xb841a189610352 0xa744238a9b0f0a 0xac4b9869b15fe 0x1340e389910012) (w 0x31c34989b903d6 0x24615689bb123e 0x354461883f0025 0x2b42032c00900ca)))) (q (q (q (w 0x1944c889bb029e 0x1eb442980bc838f 0x25844d3829b0ab6 0x2f2c02483bf004e) (w 0x264424d81c70b52 0x71e4dd830700ca 0x247c048859f03c9 0x1fba048c9bb038e)) (q (w 0xb640f741c782ea 0x35ac1ab859113b6 0x30ac0ba8bc283cb 0x7ae26589c3079e) (w 0x16741e388ef1515 0xd0e53586b085b3 0x12b43d685ef11c5 0xe944c8849b0d5a))) (q (q (w 0x23f4462888f0056 0x1a6c53580c51492 0x26ec63d8343065a 0x25844a6829b1306) (w 0x132c34989b903d6 0x2442d6899c8057 0xb7c01543438b3e 0x25844a68343126e)) (q (w 0x1b64015c69503d6 0x371433a4343907a 0x26e41a18651135e 0x1a4c41e802b1306) (w 0xa6c0da8b288057 0x334405d80c28687 0x1dc03c862c8187 0x246048899c877f))))))) (q (q (q (q (q (q (w 0x13965e8842b0db2 0x3bc1a682191b65 0xab426983050d26 0xd64092802b09ca) (w 0x75416f842889cb 0x1b6436b899c8853 0x10a449b87db0856 0x2f7c38d8713008a)) (q (w 0x214c42385ef0be2 0x1eb43a78d3d0ed6 0x1a4c4dc855b0936 0xa6c1e988fd111e) (w 0x74c0a68286808b 0x2024429820502c6 0x5360ea876b0f1e 0x13944b080450249))) (q (q (w 0x11601589a701f2 0x1144c8802b0011 0xa1e06d82d4808b 0x86216ac0ef0431) (w 0x1ac210cc0ef060a 0xad438388470562 0x269c2ad83a502aa 0x26e424d80451306)) (q (w 0x253401580091322 0x22da015c6930d2a 0x130455f404584a6 0x4c3218a1e8853) (w 0x12fc26083d089cb 0x101c272453f8972 0x24642838916880f 0x1b34323800e89cb)))) (q (q (q (w 0x12922c5c6d906b6 0x139461d44a58316 0x247a272c9151232 0x1d2420e45918056) (w 0x5e00b80d6883b 0x212051c0a30109 0x33c04240d78262 0x3360668084819f)) (q (w 0x492042c0f30109 0x2dc13040f3855a 0x9862b184de8263 0xf2022c6410089) (w 0x156c223403d816e 0x137e22e84a8888f 0x2862316c4c51855 0x30e470246478982))) (q (q (w 0x15c40d7839c8cab 0xcf21ceca1d0ae6 0xb0a33ac68b0d1e 0x31da353c2a10182) (w 0x341a053ca49014e 0x5d429846cb8a1a 0x2425d8c2b08ca 0x11960f584cb01de)) (q (w 0x7946b586a1096d 0x1414283896b0012 0x25b44aa89790d8a 0x7964aa835912ea) (w 0x2e44298c83d12d1 0x244c5c680c70012 0x49434a835908ca 0x25d40f288550fba))))) (q (q (q (q (w 0x9f400941e592aa 0x2b7c405846902ea 0x11a62fa860114fe 0x12442d380110d12) (w 0x14bc56146a1852e 0x98c391452f8a5a 0x19d45d9426388aa 0x1a4c4bb4455835e)) (q (w 0x1c4e47a8b4b0daf 0x21ec34a8ccf0e0d 0x132c34989771696 0x156c3898969074a) (w 0x14ba389c96b0936 0x141426d83fb1baa 0x1f644b8875d10ea 0x2be425385d70bbe))) (q (q (w 0x25a41d2849b12de 0x244b5869312ee 0x126c6978b148a5f 0x244b5852f0dae) (w 0x31e455e81e48a5f 0x23d44b9478d824a 0xa6c3a788470ee2 0x244c63c812503ca)) (q (w 0x156c29789070f1a 0x244b5849b12de 0x14bc389896e8a5f 0xec443b47138012) (w 0x1f1e3ec84a88f1b 0x126c2ad878d1281 0x244c34a82cd12de 0x1e36004896b0e26)))) (q (q (q (w 0xbc4349887f13d5 0x14ac0a48b4a8fb7 0x1a54349894112ee 0x25ac4b787db0936) (w 0x2554389852f0012 0x1e340f2452b8f1a 0xf1c45841e58a56 0x31c3ee8b908a57)) (q (w 0x1972297c6951282 0x18bc679892b05ca 0x1f7c4fd8b0512e2 0x25dc35685d71722) (w 0x250406386eb0d26 0x211c0f285970d2a 0x132c48989690a5e 0x344c298452f898e))) (q (q (w 0xc14178891312aa 0x21ec4a086a91256 0x7942cb86950dd6 0x16bc4b4452f8a5e) (w 0x14bc4b981e5107a 0xbc441941e58dae 0xccc47f8a1e8a63 0x191a199c4910dde)) (q (w 0x1f2c4e94647878e 0xb5236bca8b078e 0x1bbc07d471385de 0x166c14b8cf30d06) (w 0x297c23b8b3e8f1b 0x118452344778c5e 0x1b6c31886cd0b9a 0x1f2e3148a3a8c63)))))) (q (q (q (q (q (w 0x25d2389c4c50e25 0x18a443247db83ca 0x6dc2bc47e79552 0x9a23f5c71707d2) (w 0xf3c25b47ef8526 0x1664243867e9067 0x21962ef891c90a3 0x21d617281250a8d)) (q (w 0x2baa447c93b1246 0x21d6447886510ea 0x223e1aa83570025 0x242a458c6950a8d) (w 0x16fc62981eb120e 0x151c47a86eb009e 0x22c44a882df0e52 0x22c643a8dc51276))) (q (q (w 0x16fc62983591215 0x22de2ef89808b7f 0x1ca447a804f0b7d 0x331c2a386eb05be) (w 0x22c443a8dc515d6 0x133c64040f381e6 0x22c62ef899a90eb 0x299a079c0f30a8d)) (q (w 0x23fc34148e381de 0x244e21b849291df 0x12ec25b80ed13b5 0x238e17988e29257) (w 0x8d406a805903c9 0x137a4a0c0b70d2a 0x126c3bb44df818e 0x175c6798637175e)))) (q (q (q (w 0x192445286d50b4a 0x2c724aac6ab016e 0x11b400a86490a0e 0xa5c375895f0d12) (w 0x1c9445285a50bae 0x269200ac6ab12aa 0x326457549558bbe 0x56355801501e6)) (q (w 0x25a63408beb0cb1 0x18f2281c1530a05 0xd840f2463d8db6 0x2bac1f2886492db) (w 0x22c400a896c92df 0x3d434a8cc70bb6 0x1aac2a388a511fe 0x165c375867e92db))) (q (q (w 0x12fc447845b0a8e 0x25b445285d70d56 0x9e42cb854692e3 0x22943558971010a) (w 0x4a4b6c96d166e 0x25b24b8c51d0a42 0x121c009496d9ad6 0x1aac63c854692e7)) (q (w 0x274e34a8cc692f3 0x563558547002a 0x1b54099845b0485 0x4cc00a852e8267) (w 0x1b5433f89791162 0x1aac2a385970bae 0x3643244133914a 0x1ca41708a4f0986))))) (q (q (q (q (w 0x331c185859712da 0x1aac2a388a50d2a 0x3642d6886481b3 0x151c2cb80151162) (w 0x16b200ac8a50d56 0x151c45280d98b2e 0x15b45ae42438d56 0x1f643f1882d0f16)) (q (w 0x219417080c718ee 0x192414d849b0486 0x1ca434a8235198e 0x151c00a81e512da) (w 0x1f7466042438d56 0x192222dc8eb0fea 0x1aac2a3845b046a 0x151c4e988651162))) (q (q (w 0x151a22dc6ab0e4a 0x116c2a786ab0996 0x11b400a81e50486 0x151c2cb85d70cfe) (w 0x1bac3558133114a 0x563558547114a 0x22942cb86eb12bd 0x2d72099c6ab0a8e)) (q (w 0xa6c063849b0362 0x331c4b6872905c2 0x1f7435585470d2a 0x215436141b18f0a) (w 0x192409988650362 0x5431b87250c1a 0x1b0a099c6ab114a 0x5431b87250c1a)))) (q (q (q (w 0x2baa00ac6ab114a 0x4cc06a80f31806 0xa6c00a88550f0a 0x1ca42a38695198e) (w 0x250200ac6ab12da 0x4cc00a88650b5a 0x1aac45285470b2e 0xa6c5388228802b)) (q (w 0xd6c238800e81e7 0x27ec34a8da6801f 0x334405d84ad0fbe 0xc1424d847f009e) (w 0x18f2099c3a511ea 0x544aa41b18912 0xa5c24882688487 0x9f44b442698dde))) (q (q (w 0x14be14b8cf308b7 0x151c2a7c6eb001d 0x25ba31bc6ab114a 0x22dc66381490266) (w 0x126c45885650d2a 0x1c9400486490a0e 0x151c00a85050c6e 0x196231bc8a50d56)) (q (w 0x13342b2867f17f2 0x22dc2d184911416 0x175c432804b07ca 0x192424d88a50dd6) (w 0x1aac2a380150012 0x4cc45b463d95d6 0x2432488a511ea 0x4ce3558547002a)))))))) (q (q (q (q (q (q (q (w 0x4cc31e842b0291 0x331c3558547114a 0x1bac2d2852e8267 0xacc63b452f8d7e) (w 0x72442a87dd0e9e 0x29a159c49b0d82 0x1fd43f987dd1982 0x230447c846d11d6)) (q (w 0xacc30686210cfe 0x1bac5d7885d0bae 0x243248637114a 0x90c3558547002a) (w 0x168c5dc88b6814f 0x22c42978aeb014e 0x22942eb86bf0266 0x24324849b175e))) (q (q (w 0x331c3558547002a 0x1c942a788a4802b 0x1a543558547002a 0x1b7a00ac6ab0a8e) (w 0x14845c440a7836a 0xace32a8b768267 0x252c49a82e5149d 0x2452297c98f123a)) (q (w 0x18de4bd8943149e 0x249c4978a4f1219 0x243c171893e8c7b 0xa6c5ea43e787ce) (w 0xe9452c8b708c93 0x2ebc3a746558ab6 0x1c960c380128dbf 0x14d2394c27d1b45)))) (q (q (q (w 0x2844dd485d80f6 0x2864e0896712a6 0x219623b862f0b9d 0x22de11a8cbb03c9) (w 0x1b0a460c3a51151 0x8a2101c9a30406 0x35a44d548eb864a 0x79434a80a091f3)) (q (w 0x24f434982351992 0x3252050c0b701aa 0x16741f649278d2a 0x24fe4dd877b135a) (w 0x26ac4dc860f1365 0x384434a8c169283 0x24cc3b888470ffe 0x16744a085a90c1e))) (q (q (w 0x2d8c34a894a92ab 0x24d43b888470ffe 0x25542ce89a50b52 0x25566e2859d1282) (w 0x16741b783591375 0x1a544a6496d92aa 0xd4c0f2831112df 0x24dc4d3896d12c2)) (q (w 0x25046e289551376 0xc462ce85a906de 0x7941518dc513f9 0x26444d7856306a6) (w 0x260c1b789bb016e 0xd644b089a70622 0x2602151c36f1376 0x237a4aac97f0c1e))))) (q (q (q (q (w 0xa8c4aa8941175e 0x1dec4d642a38622 0x237e2848a2c8ef7 0x249e4dd8ae9124d) (w 0x295c2938cc9094d 0x167c49e89271006 0x25ba493c2a30622 0x184449b8afd1c22)) (q (w 0xa8c6e2859f124e 0xe0446f83bc924f 0x31841908b590626 0x212c3de87f707ba) (w 0x10423c8b7b108e 0xc9e17283268703 0x2e741eec35b112d 0xc9e19389468f7b))) (q (q (w 0x237e493860d0f79 0x261a493c69512a1 0x237c4ca8ddf1512 0x252a46fcdc50622) (w 0x24d44c086950eca 0xc4446f89b3135e 0x2172188c2a30b3e 0x2dc4da885d8d2a)) (q (w 0xc442cf823503ca 0x371457e48df8546 0x237c18880b71ba6 0x24d47088124926b) (w 0x374c2cf8611126e 0xa8c18880b711be 0x1a4c18880b7127e 0xc461ee8ba68547)))) (q (q (q (w 0x237e4c88611131d 0x77a49ac0850975 0xdbc3068b670b5e 0x77e30886931366) (w 0x1a6c6e280d513fd 0x31c355834d1b6e 0x164435f8695192a 0x1e14384436f83be)) (q (w 0x79434d8b1311d6 0xb8414d80c70d56 0x16dc63e46118b22 0x237c24d8a6118ee) (w 0x258414d8611046a 0x325406389af06de 0x77c2c886bf0d2a 0x7920efc1df0c0a))) (q (q (w 0x26442c88353149e 0x16444b082e1016e 0x183418889b9129a 0xd640ef89bb0d2a) (w 0x16bc1b7c1df1376 0x77c1a9877a8b23 0x1b7c42345b786de 0x1a541ac8cfd0762)) (q (w 0x183c4c785b70936 0xdbc0ef877b016e 0x1aa426989548763 0xa8c36c83050b22) (w 0x134e1b781df0ef6 0x1e1426982291235 0x16244ae88af108e 0x1a541ac81e5182e)))))) (q (q (q (q (q (w 0x1dec35583b106a6 0x25021d8c36f03be 0x18343bd83b10622 0x2e62188c36f03be) (w 0x12c457043b193d2 0xfb436c86a90b1a 0xc44349860d03be 0xa8c3068a8b0546)) (q (w 0x344c49e42a38622 0x2624492896712a6 0xc0c17e81df18f2 0xa8c18282f1107a) (w 0xe0419343ed8622 0xc9c430890e864f 0x18dc29786150c26 0xd4c68881e50c7a))) (q (q (w 0x2841b38b6b0d26 0xb742bd836f03be 0xbc441e830305fa 0xfb418882a3060a) (w 0x1b646a886cc8143 0x119458c896683bf 0xfdc1c683ae8547 0x4a17ec4cd07f2)) (q (w 0x162188c36106be 0x286c33e43278dda 0x12c19983c107f2 0x133424888f502be) (w 0x1a544a943338b3a 0xd8607685da86bf 0x7921b3cb4512cd 0x1f741a6884716ee)))) (q (q (q (w 0x249409280c7095e 0x335c016436f9382 0xdbe664836e805b 0x494156829b1599) (w 0xdbe349836f12ce 0x254c5bb8147108d 0xe0611a869503ca 0x312c06282df0a31)) (q (w 0x1f7434a884712a6 0xe044cb8527167a 0x226c46881eb12ce 0x27044c4836f1212) (w 0xdbe49e86931992 0x156c2938bb90249 0x26241b789ad0012 0x125c423436f927a))) (q (q (w 0xe3641e836e8703 0x2ed21c0c3810ee1 0x200447a82dd05e2 0x26b40da83811376) (w 0xe341b783cb0012 0xdbe49e869512a6 0xe364c885071339 0x1d241d7c70d1319)) (q (w 0xe36222838d0a0e 0x18d42e7822f1b2d 0x9540a8806e8783 0x25140d5896a84ab) (w 0x50c08141ab925e 0x27404041418282 0x114c26d40819492 0x2eaa04ec3bb089a))))) (q (q (q (q (w 0xa3c3778af50fa6 0xfe62cf85ac87db 0x30da229c59b19e5 0xc9414e82c11076) (w 0x24a4170890c892f 0x1aa21f3c2ad07ce 0x224c4e644b18606 0x347458144d39192)) (q (w 0x19b228cc35b0dba 0x2fac3438bed0fa6 0x14be0c68af50912 0x4b2295c4c10a55) (w 0x1a9434a821b0342 0xc0c37582970b4a 0x4b42d789ba825b 0x1344e0898906de))) (q (q (w 0x68626384cb0d26 0xdba2c4c36f10f6 0x1dc41e5459190f6 0x16a44c48147108e) (w 0xd7c2c489bb06de 0x1f7455589c0828f 0x4c44cb8cc10d26 0x16244dd81a106de)) (q (w 0x4c20a3c14706be 0x2492098c0090b3e 0x9c5e04147828e 0x149c2c4859f0d26) (w 0xd7e1b781a10262 0x1dc442382a30249 0x156c09885271382 0x26b40d0836f028e)))) (q (q (q (w 0x1a4c2c489bb06be 0x51e258836e8263 0x254c49283d51a15 0x26241b782ff060e) (w 0x249416a83668343 0x17945c98d0b0ff6 0x68434981251382 0x149c26185911376)) (q (w 0x4c44d680090ab6 0x130c0a341a19312 0xdbc0d0859f0dda 0xdbc098842b0262) (w 0x51e17d8af48263 0x61c2a686191b69 0xa8e62082848343 0xb9447081eb11a9))) (q (q (w 0xecc55942ff85be 0x20941ec82070cc6 0x20143fe87c10e16 0x17941d28c5b1006) (w 0x6d447e88e9120a 0x4942cb859d0d26 0x240404b80930132 0x4c1a8847686bf)) (q (w 0x1a0433f826b08ae 0x18bc2fa85cf0b9a 0xd9e0e58a5e84d7 0x297a1b7c6931201) (w 0x24c10343cb86be 0x17221eac1b5012e 0x284c2e78b490256 0x1dac63a88e5063a))))))) (q (q (q (q (q (q (w 0x24141e581cb07aa 0xd7c31788dd06de 0x239419a89ee863b 0xf5219ac76b18ea) (w 0xd7c18e833506ce 0x18bc46e836f120a 0x31d41a688e4863b 0x297c0e583d50ed6)) (q (w 0x7c41b7890506be 0x7e452f8277034a 0x9de18e88dd06be 0xb7c0e58c3111c1) (w 0x1db418a820705ba 0xd7c04b8093104e 0x179433488dd036a 0x25c04c827711fa))) (q (q (w 0x23c2103c36f120a 0x1a5448042778626 0x209a103c2070627 0x23f405086651702) (w 0x1c411f80970132 0x1d402a807300a2 0x1ab218ac20700a6 0x23540638103109a)) (q (w 0xc542cb86eb12be 0x24c04a85df05fe 0x1cc0288071047e 0x2374029807500aa) (w 0x2412081c2070626 0x240408182078d26 0x2dd42ad8bb88207 0x1d402880550206)))) (q (q (q (w 0x8fe038807300a6 0x23d446a82e509bd 0x23b424d823f11d2 0x24c04a81250012) (w 0x2e8433441038206 0x23f404b80990bca 0x25e48082070206 0x26614b83010d3d)) (q (w 0x23f436b85af11d1 0x25c46c859f10f6 0x40e1b789051202 0x81e4808c6f0249) (w 0x1fd446a88e90fba 0x40c13b84cb098e 0x81a081c9010a66 0x25406382e108ba))) (q (q (w 0x16b448040938126 0x235404988e8812b 0x70447080950c8e 0x40c478869511ba) (w 0x240404b88d90b3e 0x24c3868b748127 0x14c03a805100aa 0x4b204ac07100e6)) (q (w 0x1bac4af84c7009a 0x25447e85a510f6 0x241404b88d91202 0x1c3447e409586de) (w 0x241404a84c310f6 0x2dd404b88d906de 0x1d402880550126 0x2404038807300a6))))) (q (q (q (q (w 0x126c525889880a3 0x1b645e588e9074a 0xc0c02889090152 0x146480809711b2) (w 0x20b43c5856d14c5 0x31dc53087d90fc6 0x14e4c5849b1342 0x1562cf864103bd)) (q (w 0x4a038c0910249 0x20fc2c6864313aa 0xa6c02940738b3e 0x1d6063840f13ce) (w 0x29043f984e50d82 0x4941d887d91492 0x2a144b240918d26 0x92c0be85368127))) (q (q (w 0x298c029801f111a 0x24c14d82e10452 0x1fcc27280c700ea 0x1f8c52489d90f16) (w 0x187c4f483b10fb2 0x1a4c09280710122 0x130c3768d58803f 0x7c0c3852100a7)) (q (w 0x1d60a4812c803f 0x3572029c18700a5 0x18340d48cab18a2 0x3c40f18a27042e) (w 0x8d40f283cd0606 0x70400f8693024a 0xf3c41f80130262 0x9c026807500e6)))) (q (q (q (w 0x24602a86950b3e 0x24e0f28cab0249 0x261c3618a45171d 0x1c434980931342) (w 0x2e420885028127 0x78c55084ef09d2 0x244049860d0b1e 0x7c11a852900a6)) (q (w 0xf341e7801300ea 0x20fc02680730766 0x1a5434980550262 0x7e2cf80270382) (w 0x4c07681c70971 0x7c265892b079e 0x9aa00fc83f0b3e 0x26a44d880538b32))) (q (q (w 0x1b94349855b0aba 0x14e372805280ab 0x7ca039c5a719e5 0x248405d84c91672) (w 0xc7c2fa8c33058a 0x1a4c19b8975053a 0x5ba048ca5b091a 0x24433c409389ee)) (q (w 0xc7c4168781057e 0x126c19b8975053a 0x1a4c52d8093188e 0x320a02ac1b500aa) (w 0x123402a89390b4e 0x15652d85f50d26 0xe944d4855b105d 0x1a5c4a7829d0123)))))) (q (q (q (q (q (w 0x296c0498c470936 0x256349833712ea 0x27c2048c0911309 0x1b9434980051962) (w 0x258c1a68974812f 0x24414d829d0153 0x1a5c4a78c470936 0x13cc5a940918d26)) (q (w 0x24400284f713e2 0x1b942fa80950d7a 0x41a002c693130a 0x4c490806301da) (w 0xde41bd83e5047a 0x311c342849b051e 0xd24049840b085a 0x253c19b8a5b068e))) (q (q (w 0x173c4c286e50d2e 0x1e3402786931272 0x14c31785f50b9a 0x30bc1a68b3e8123) (w 0x7c41ab8cb508ae 0x29ec2ca81a504e6 0x1a4c029878d0b9e 0x1b9404886bd0862)) (q (w 0x24e2fa862f0b9a 0x27c42798493185d 0x1af4218809317d2 0x14c31785cd0122) (w 0xf8a029c6e50bea 0x25c270801302e2 0x1af427c80eb0782 0x253c029800500aa)))) (q (q (q (w 0x1b942fa86930d2e 0x36d44ea86188123 0x1414a85bd0922 0x2a2049c5f500a6) (w 0x1d643a78b710536 0x267c28384db0fd2 0x29ec24d809309fa 0x156c1fd8091188e)) (q (w 0x15431889bf0d7a 0x1b9434b894f000a 0x14c34989a90bea 0x258c14d8a308123) (w 0x13f44cf850706ae 0xd5c18440938936 0x6841be826915a6 0x24c14a85bd02ea))) (q (q (w 0x26fc35e855b188e 0x186430689a90c62 0x1402a80910b9a 0x1a4c34b894f00a6) (w 0xf8a049c6e50bea 0x25c1a881750b56 0x2442e686190126 0x14c00280550d7a)) (q (w 0x17d43498697129e 0x9444ba40918dca 0x183431985071bee 0x311c2e6899f0936) (w 0x24401e843109f6 0x15435e8631137e 0x14c4d480050ab6 0x1a4c3728697129e))))) (q (q (q (q (w 0xa9437b40058bea 0x228c0da8a22807b 0x156c2d185a51166 0x179434988cc80a7) (w 0x14c46288a316c6 0x2314415877080a7 0xd436786d5119a 0x1b8446640558066)) (q (w 0x15602a88d10e1a 0x154048c6eb1189 0x147431640559192 0x2561b488968127) (w 0x324204bc1251191 0x223201ac02f006a 0x22ca054c2dd05ea 0x1540548bcb006a))) (q (q (w 0x1e5440787c11192 0xd604b8e1d1022 0x144c172895f113d 0x25c01a88a300a6) (w 0x202440887fd0e16 0x156c46480551c3a 0xc8438187ba806b 0x23342f286ed1172)) (q (w 0x24401a88bd1042 0x23342d7809080a7 0x1b8402984c71166 0x1562cf82a880a7) (w 0x15445182df014d 0x1a5445588a70536 0xbc01881eb0996 0xd445e80530066)))) (q (q (q (w 0xc6063865c805f 0xb94289876b0ffa 0xbc44f8695114e 0xd445e883d1166) (w 0x161445c40339146 0x233412180a10986 0x1a4c00f86a9118a 0x1a542cf830300ea)) (q (w 0xbc02688b30066 0xd445e8053107a 0xf1c264892a805f 0x147c0ff40338b42) (w 0xbe01788c8806b 0x25c2029c18d10e9 0x1562488cd307da 0x1d636e851f0aa5))) (q (q (w 0x133c0c680551901 0x24626484b680ab 0x28f204bc7690385 0x422053c6db08e2) (w 0x101a054c18501da 0x2b144b140eb8b42 0x40e4df89751352 0x15d20b7cd7312e9)) (q (w 0x70e6818ddf0c36 0x273a085c3050215 0x1445c341c780a2 0x7ce028871683bf) (w 0x1c6a103c0510e31 0x14402e423d80a2 0x8fe028871e80bb 0x1f2121c0510dfd))))))))) (q (q (q (q (q (q (q (q (w 0x1c0203ec02f00a2 0x1c8a125c02f00a2 0x1c9a135c051005e 0x272a13bc02f00a2) (w 0x1bc2154c02f00a2 0xbc37c42c5805e 0xbfe01786f485eb 0x1bf2003c02f000d)) (q (w 0x1446084313805e 0xbc5bf4315805e 0x144017881c863b 0xcd6017885e8643) (w 0x30fa1afc02f1439 0xbc6454367805e 0xdbe0288a7c86d3 0xde601780511139))) (q (q (w 0x30d21d8c02f08dd 0x14460943c1805e 0x1446af43cb805e 0x144017824487ab) (w 0xbc0288ccc848b 0xf960178cd887b3 0x101e028802f1ae9 0x4ee028802f0275)) (q (w 0x138a205c0510f4d 0x19da207c051005e 0x1443b1445d805e 0xbc0288cca88df) (w 0xbc02883a888e3 0xfa602883e88753 0x113e0178051089d 0x98a0a6c02f0299)))) (q (q (q (w 0xe72131c051005e 0x2dca1cec051005e 0x19a23bc051005e 0x1faa033c02f00a2) (w 0xbc040448d80a2 0x1443aa408180a2 0x14602884d28927 0x7ca017c02f0079)) (q (w 0xb140f9403d84d6 0x134e42a86c48963 0x7ca118c23100dd 0x194c4b144df8c7e) (w 0x5bc41644e39272 0x17408c82fe89cb 0x1edc3d985e9035e 0x22604489b08233))) (q (q (w 0x34aa281c0150d59 0x284044433b8676 0x12dc1e78d588113 0x15f422688b48143) (w 0x21544298b4d102a 0x158c30b84490d82 0x23fc3af80128893 0x640fb45139572)) (q (w 0x22e046808b07a2 0x11da28fc7b504ed 0x367a23bc2230442 0x296c551452794b6) (w 0x161617189f68a6f 0xf261c883c91b9d 0x1e14254868f0581 0x26540638b790fba))))) (q (q (q (q (w 0x1c3403842c18d26 0x10ac36c86eb0262 0x1f745c8897b1776 0x7044c686b1108e) (w 0x31c16082e112b2 0x1c2160c693132a 0x263436c86eb14f2 0x16a40138bcb0856)) (q (w 0x12bc5c8837912f6 0x31c3ff87dd194a 0x2654160832d0606 0x29cc67940718d26) (w 0x17944c885a50dd6 0x265435685030bae 0xc940f28071108e 0x1c634989950582))) (q (q (w 0x492160cba90d85 0x16bc4bd407180e2 0x265403889170066 0x1b6409843038d26) (w 0x2654181898d0e1a 0x1bac4c843038d26 0x132c51043038606 0x2f444bd86930e6a)) (q (w 0x1c603889170606 0x22444c88821075d 0xb44bd82f1098e 0x26542328917024a) (w 0x4c4038892f0d26 0x20f44c643038a66 0x26443b2807f12f6 0x2654038892f024a)))) (q (q (q (w 0x165c4af8b6a80ff 0xebe3758071107a 0x26342ad833d0299 0xcac03f865b075e) (w 0xa6c0da82df154a 0x1c44978695024a 0xc0c4ca813112b2 0x21c4598407f988e)) (q (w 0x162630e82a88607 0x2dea2c8c6951289 0x24bc57489fb1092 0x1676623899500e2) (w 0x245c1728cd716b9 0xccc2cb897b0b5a 0x167e038892f036a 0x2634610834d12b1))) (q (q (w 0x1fec51281310b3e 0x264470888050f16 0x24bc03f898b0b3a 0x263c623899500e2) (w 0x1ff4638459d8b22 0x130c16c897b18f6 0x1c344c6807f1316 0x17944ac82df0536)) (q (w 0x24bc0da81311322 0x265434a894500e2 0x278216cc34d188e 0x1daa2d2cdb50912) (w 0x156c0ea8205067a 0x256416f829b036a 0x2514038892f069a 0xebc4c642058d2a)))))) (q (q (q (q (q (w 0x262c2d2827f040a 0x1a5416c834d00fe 0xb64539859c840b 0xebc1a78204875f) (w 0xccc2d68b2e840b 0x175c5a0898d0b2e 0xb641a68959040a 0x1fc4c58071125e)) (q (w 0x532102c695128a 0xafc5d687830be2 0xafe0da829b05be 0x4c432d86950355) (w 0x8620d5c20500e2 0x327c172891709a2 0x2564178887f12f6 0x1fc4c58131057e))) (q (q (w 0xa74038892f1322 0x6ac6238995064a 0xc2102c20503ca 0x25ec48b89fb05ca) (w 0x167c19985ad0f0e 0x24bc102898d0b2e 0x264403f898b00e2 0x153c018c5910356)) (q (w 0x21241a98cfc8357 0x24bc1568ae913f6 0x263c4c8803100e2 0x112038c5910356) (w 0x8e4038420588c2 0x1a4c4ca40718062 0x147c1dd407180e2 0xafe1808c668433)))) (q (q (q (w 0xb661e884670b99 0xcce06080c90961 0xebe1d28a5518e1 0x30a2230c57b120d) (w 0xecc2c58353040a 0x1efc4698b8f1366 0x26ac43387df13f6 0x31e44d080b708c2)) (q (w 0x2be2102c9b9130e 0x153c10244618936 0x9cc44a4205907a 0x111c17f8b0e84e7) (w 0x20244128a95168e 0x81610289068a3f 0x2d62295c52b0011 0x7ca2c5c9a10e92))) (q (q (w 0x344c4a8459187b2 0x21ec2cec6951276 0x16762ce89868b3f 0x242ad89f30061) (w 0xc22d5c2051356 0x3546ef8dc513fa 0x31c14d85ab003e 0x186c2cf859d024a)) (q (w 0x2c5a2cec987040a 0x248a0e8c61f03a2 0x261a2cec9650b3a 0xc424d89ab1582) (w 0x259409282050012 0x160e2c1858a8b3f 0x51405d80db0215 0x8d43c581e50586))))) (q (q (q (q (w 0x15d44ca878f100a 0xa6c345849b0cea 0x1aa2085c1b505be 0x7941568327110e) (w 0x167410289c1060a 0xc9e09281f90b3e 0x7e402780c3130d 0xc44c38583060a)) (q (w 0x42c16f89b9040a 0x16740fc804f024a 0xc9c11a861b12ca 0x1bac2cb86a88187) (w 0x167c2ce83050186 0x234c43d89b88187 0xc424d882d0ff6 0xa6c4d980d51bbe))) (q (q (w 0x24ec34a8951003e 0x25944c3859f0186 0x42e26580c3840a 0x352193c4c30185) (w 0x162e2cf80d5803e 0x4b42c1c5831371 0x134193858b0062 0x42e4c382050216)) (q (w 0x24ec4918d130249 0x132c4c389650216 0x35400440c38186 0x223a085c8b701ab) (w 0xc9e06180091186 0x1e2c0f587511245 0xc9c4d981c3100a 0xa7406a893b071e)))) (q (q (q (w 0x8d40f2869512a2 0x25da0e1c0c30012 0x26ac32a81eb869a 0x25445cf80c70382) (w 0x30c4c389230d2a 0x8140e180310936 0x81423f8464864f 0xb522c5c3270186)) (q (w 0x261c2c5858309a2 0xbdc10281c30062 0x353a0e1c0c3064e 0x270c61582db1936) (w 0x70c02784cb01de 0x30e061832705ee 0xc424d8c1503d5 0x23e42ad8d4d040a))) (q (q (w 0x254429589c11356 0x20f406182050d2a 0x20f406141c38186 0x26ac47c8c0483d7) (w 0x70c4b2829b03d6 0x126c49d869512a2 0x814061852b0062 0xb5628e8cea8387)) (q (w 0x70e061842b0385 0x119424d8a871665 0x3540e08031083a 0x254410281c31342) (w 0x126c3a742f78d2a 0x10742ad803110aa 0x70c4d089ab0012 0xbdc4b2829b040a))))))) (q (q (q (q (q (q (w 0x28e217bc69512a2 0x1a541c787ff015e 0xe3417b803110aa 0x20844d58009083a) (w 0x26e426381c31342 0x2be06182051382 0x2ccc14d846512c9 0x126c4e08271040a)) (q (w 0x8144d087490062 0x2a3a0e1c9270012 0x2bc06181c310ee 0xc424d89ab0ab6) (w 0xc64938009040a 0xe3c4b283b31451 0x21ec298815f1276 0x248c34a8125018e))) (q (q (w 0xc447a8491099a 0x2bc2d189ab0ab6 0x1dd2018c1eb0186 0x1a4c01840af85ea) (w 0x30e24d8d0a8063 0x10041fe82210961 0x1b2428882a882bf 0x3fa0e1c2ab05fe)) (q (w 0x24b20f5c2d30e76 0x126c4e4420593ca 0x126c4e4897c85ef 0xe3605b898b064f) (w 0x25f400482f700e1 0x25f40968bb0871f 0x256a096c04d1232 0x1ec19281c10826)))) (q (q (q (w 0x2411a813103ca 0x1a3c24d8071016e 0x19a1fec919018e 0x104e17088731882) (w 0x104c4ad81c11761 0xe2c63a878f10a6 0xe3c038823503ca 0x24644be8131064e)) (q (w 0xe341fe899d055a 0x126c096438d933a 0x1d1c3a9438f871a 0x2b5c09c80ad0302) (w 0x1e6c3528b9b1262 0x5145fd87810396 0x31c170822910e6 0x6ac11a838b03ca))) (q (q (w 0x1a2c4ef40ad855a 0x256c0e0812d1262 0x31d439e878f015a 0x8d40f2838b064a) (w 0xe341c781ab0012 0x13448c897d055a 0x1afc10140ad824a 0x4b663f87fb1482)) (q (w 0xc9409cc35303c9 0x1a544a381818d66 0x27ec424812d1346 0x4c2096c8b118fe) (w 0x256c00789990c9e 0x24c402785bf0b2e 0x1a5443d895f128e 0x2b4265812d0dd6))))) (q (q (q (q (w 0x19465d400f9336 0x2b411a81e5016e 0x194193807080cb 0x8e40074065933a) (w 0xa6c0aa8998801f 0x257c092895b0b2e 0x25f4038849b1216 0x3c03286eb015a)) (q (w 0x242cb895e801f 0x2b403286eb001e 0x131c17886a8801f 0x196375800f0b46) (w 0x298c3758a3313f1 0x256c14d882d0f02 0x126c47a891900ca 0x244cc855b00e2))) (q (q (w 0x131c2d181250dae 0x20f40074065801e 0x24c436c8bba815b 0x4b64a387ff16c6) (w 0x251c09688470301 0x1944ce85e5001e 0x131c519412d8d2a 0x1b644a383431262)) (q (w 0x126c096895b0d2a 0x266422280710ab6 0x3c35580ad0012 0x3e032899d0bca) (w 0x4c2032c83d0011 0x19403f40ad8d8a 0x31d442980ad0a0e 0x494007813103ca)))) (q (q (q (w 0x9e2d4802680cb 0x19411a80bd00e1 0x7da03fc00f0262 0xc1c02481351b7a) (w 0x33b443d85a9043e 0x140c26d85d707f6 0x29ac3d18cc10d5a 0x1fc42a88530fba)) (q (w 0x49415684c7004e 0x8d403885070936 0x9e007813100ca 0x21dc01b856d14c1) (w 0x126c30583e7018e 0xde35581e90536 0x172c01b8ab10055 0x1c428386ab0d2a))) (q (q (w 0x23d401bc1310012 0x24340da814c80cb 0x1eb469e88770be2 0x2c1a03fc55b0536) (w 0x49416e807f04e2 0x1c4283849b1122 0xdc32d81310012 0x131c0078027107a)) (q (w 0x9c41e80650d2a 0x6d45284037801e 0x257448d812505c6 0x1c424d80371266) (w 0x9c41e80650012 0x2ac45684027801e 0x4c428388470fba 0x1dc41388ad0806f)))))) (q (q (q (q (q (w 0xde0988507006e 0x3ec0f881a50ba1 0x18bc52f867f04da 0x1ab428185d7003e) (w 0x255a032c6eb0b2e 0x2a04032407f967a 0x1c42838027006e 0xde00781310216)) (q (w 0x19600780bd0261 0x1d3c54e829b065d 0x25fc11f855b0f52 0x4f41268b3d10fa) (w 0x1ac426d84dd084a 0x1f7453587a30d5a 0x126c032885510a6 0x19600781310a0e))) (q (q (w 0xdc032827100fd 0x4c408580710a0e 0x2452013c027001e 0x1c201bc943018e) (w 0x4c402c80d50bf6 0x3c5bb88410d2a 0xd340f2400f824a 0x3e013800f00b3)) (q (w 0x361c25f402786b2 0x192c3268b0280cb 0x2b600787bd00ff 0x183c284840514b9) (w 0x111c28f87cf0552 0xe7c1d3800705fe 0x2d344148705054e 0x29ac69e8cff032e)))) (q (q (q (w 0x17941c088471092 0x2f624d87710b5e 0x2eba085c54f001d 0xa6c2f28d3d0472) (w 0x1c424d895d134e 0x2b4013800f016e 0x210a013c1250216 0x1ddc09c40ad8eba)) (q (w 0x2dc038849b0ab6 0x3e0138125001e 0x12b2013c55b0179 0x368a012c0250042) (w 0x176c00940bd869e 0x133416a834f017a 0x10f450540bd801e 0x298a085c2fd0026))) (q (q (w 0x10ac42e412d836a 0x7940078c790262 0x42c63540bd817a 0x1594025851d0a42) (w 0x168c24888f50856 0x2d6a05ec00f017a 0x8144a48a9f0642 0x1f64500879502c6)) (q (w 0x1d3434888550ff6 0x244414d874f105a 0x2ddc02c410b97be 0x130c443853080b3) (w 0x4c43c2849707ce 0x794004800f18f2 0x219209ac125046a 0x175c00a86e90b2e))))) (q (q (q (q (w 0x4c43f688d71b6e 0x24092800f18f2 0x211a004c23503ca 0xcca004c009026a) (w 0xe642f885ef0ac2 0x1f3462d84ad1446 0x4d60da8025122a 0x1a9c014832b08e1)) (q (w 0xb942568889058e 0x8140da8135018e 0x1ffc3ee8785004a 0x295c2b584ac8053) (w 0x4d63c08789105a 0x2d742b6856f105d 0xb0a09cc0c7026a 0x1eac0854135826a))) (q (q (w 0x30409083e507f6 0x7cc0da8745026a 0xa6c09c8869121a 0xc6c02c83e71222) (w 0x140c2eb85e50bde 0x2f7c0628b770d5a 0x126c01487e9108e 0x31e4098800900e2)) (q (w 0x2609280bd001e 0x3c2f28149123d 0x2f409280c70012 0x247400f891a8053) (w 0x211c01d855d0ab6 0x31c1d280290d5a 0x126c09280bd006e 0xa600480d500e2)))) (q (q (q (w 0x156c38382b102a9 0xde0a48983134e 0xe9401dc1491305 0x2f400786b1006e) (w 0x354038849b024a 0x7e00a801f0bca 0x211c3ee8b910075 0x2f400785e5003e)) (q (w 0x354038802914c2 0x3c1fc80098012 0x11d41518668803f 0x6dc1ce83330efa) (w 0x3240608bbd0abe 0xe9425682b518e2 0x2904012801f15aa 0x21043ff87dd1052))) (q (q (w 0x179435688471092 0x11fc038802b0936 0x31e409881f901aa 0x2409280bd0d56) (w 0x1d9456a401f801e 0x3c63c813115ca 0x7c09280bd0d56 0x1652012c0090056)) (q (w 0x147425a87291206 0x6345d280a1021a 0x7c02784d10dda 0x3c0048025017a) (w 0x364012c009060a 0x2aea014c00f0012 0x2f400f804f09a2 0x1c72015c00f0012)))))))) (q (q (q (q (q (q (w 0x9d40d38017802e 0x2bd45ec815103ea 0x37d201bc0ef051e 0xee00984890a3a) (w 0xac1828cd1006e 0x13c00483610052 0x3c01280bd003e 0xbd43e440098d2a)) (q (w 0x7e14b867a801f 0x3204012c83109f9 0x131443640298922 0xde3498cae8057) (w 0x2fba02cc489111d 0x28ac49a40a18602 0x2f61e38599166a 0x1d6262818d00e9))) (q (q (w 0xfd205ec4c10179 0x1cb40b4818b1206 0x122424786ef0682 0x36624d847a81ab) (w 0x2efa004c0090061 0x1a0a018c07f0dba 0x1b441b5407f8c5e 0x4860a1840a8217)) (q (w 0x1aba092c29715e9 0x4e62b98135856e 0xf20a1c5ef040d 0xd3c4f0403d8bd6) (w 0x15540c589d68293 0x27420a6c6e70d7a 0x202c53f41518872 0x58e37780250d7a)))) (q (q (q (w 0x51443980dd038d 0x1bbc5f1853682d3 0x69633784688303 0x29a038c0711325) (w 0xf6436140a786ba 0x706422871c8357 0x1b4c0f2cd1d148d 0x79c1b2888e83d3)) (q (w 0xd6c5468b0283cf 0xf0c00941f18da6 0x7de1038d0083eb 0x26fa101cc5d03e5) (w 0x1b2c1d841318262 0x87e285880c840b 0x170211ac3b3100d 0x1c211cc5c308ee))) (q (q (w 0x1e409140b7816e 0x7c61ee81f0849b 0x26f20c9c1fb0325 0x34434c41fb8012) (w 0xf0c04840d18012 0x854180804c8123 0x9b600485b2842b 0x2482138c0091351)) (q (w 0x2426a42758012 0xad600489848563 0x26da15bc0090d31 0x244b142c78012) (w 0xbf6004830885e3 0x224a180c0091361 0x244cf43058012 0xc260048938860f))))) (q (q (q (q (w 0x83a18dc00915e1 0x246dc420f8012 0xc9e0048dc28643 0x151a195c009118d) (w 0x2443c435b8012 0xd86004843486bb 0x27d21b5c00911f5 0x2408143818012)) (q (w 0x14600480508207 0x5ba1c5c00913b9 0x24272416f8012 0xe3e00484e2871b) (w 0x27b2004c009195d 0x1ad46de43998e3a 0x3bc17982da873b 0xe961aa897085e7))) (q (q (w 0x1c21d8c4ef00e1 0x139c03843dd89d6 0xfd61fd815a87cf 0x171216ac4c105a9) (w 0x10bc47b43f985f2 0xf1631c83c487fb 0x2142205c6e70d41 0x14b404844138c72)) (q (w 0x8e011846e8123 0x93a074c5a101d1 0x84199424f8dce 0xcce03685268043) (w 0x14ba20ec06b0949 0xf3431144258dde 0x104403840198032 0x105e20b80708823)))) (q (q (q (w 0x1c2204c40900e1 0x1054038442b8a4a 0x10d62788070882b 0x1c221ec4f300e1) (w 0x1454038444589ea 0x119628b8070888f 0x1c2234c51b00e1 0x13dc038446f8a52)) (q (w 0x4be097807088e3 0x1c2095c12b00e1 0x13e40384127824e 0x11ee270807088ef) (w 0x1c206bc0d700e1 0x13a4038447f9542 0x1c62768070892f 0x13fa20cc4d70831))) (q (q (w 0x135c28044a589ae 0xf261e683c88963 0x4a144c2a30511 0x25408542a385aa) (w 0xbfc0eb824a812b 0x42e1dd87b30f6e 0xb1a0ebc6970a69 0x12fa1ddc3010bb2)) (q (w 0x29c1dd44c38786 0x132e1e0823c898f 0xc5a266c16f1461 0xa740eb44d18eb6) (w 0x135e24d8a3089ab 0xc7c03882f3031d 0xbb418b830f0222 0x20540e585c707f6)))))) (q (q (q (q (q (w 0x215442987310f3a 0x89437282970d92 0x2d443978810831f 0x6bc0c78309039e) (w 0x2e0a0c7c55d044a 0x21543ee878519b6 0x841b381f30d92 0x135c2f0849d031e)) (q (w 0x28c4182855d0bc6 0x2413886970a6a 0x131c09883bb09aa 0x63e1ad83010aba) (w 0x8940d781d90e5d 0x26415a41cf8aba 0x307c54a81cb0752 0xc3c08982750446))) (q (q (w 0x7cc1918b9b0452 0x193c18481cf06ce 0x178c2f083050a6a 0x2d343c28a3110b6) (w 0x214c644879d10aa 0x1a5c178855d1792 0x4c41388009031e 0xd6c1dd84c709aa)) (q (w 0x137c18b418f8602 0x214c3c2879d1706 0x23fc364815910aa 0x22845fd41cf8c1a) (w 0xbc4184838f039a 0x1376372845289af 0x2a7424d81cf09ae 0xc140008225035e)))) (q (q (q (w 0x629a82f10aba 0xb14187832303e5 0x214c2b3879d1912 0x31b418b41cf90aa) (w 0x1d3c348879f0f2a 0x81c0f982a906ce 0xc8c51b8b8289af 0xc241c781b509ae)) (q (w 0x1834312862709ba 0x157418281cf0d92 0x73e000853505e2 0x44c0ee80e305ad) (w 0x31945cd822905be 0x1e143c8879d0646 0x214c39b876703e6 0x127c1b4836710aa))) (q (q (w 0x88c2dd8a310d92 0x1a5c29a8001039e 0x157418285d705e2 0x15ec09885e30bc2) (w 0x2e0c2b784068003 0x21540f987dd0f0a 0xc1451886c906ce 0x12b42b78b828227)) (q (w 0x73e06487dd0f0a 0x7b41848bb90569 0x8a613a81dd91c6 0x178c2f0855d0225) (w 0xb5e11285bb0262 0x9d46608ab50fb1 0x7762ae849b03ba 0x4c416fc55d1461))))) (q (q (q (q (w 0x1d2c1268b1089af 0xc5c02e82430f9e 0x1e143ce88151706 0x1b240d7885510a6) (w 0x135c24f849d0226 0x17842ae830503ba 0xb5c00081310bc6 0x3bc51f872a8227)) (q (w 0x15d413a87fb05de 0xd740f9802d06ce 0x6d46478b83056a 0x29dc18284dd0612) (w 0x288c64782b483bb 0xc240da88390ff6 0x15742eb81dd09ba 0x44c30685e30bc2))) (q (q (w 0x6000813105ae 0x44e237842b0025 0x13540c7800103ad 0xc041ad83bb098e) (w 0x81c0d78b828003 0x63e18282a900a2 0x171c08883fb0761 0x215443741dd862e)) (q (w 0x1c4422b8830849b 0x11c41bf806f0836 0x45c24b83b100a2 0x4dc19183270222) (w 0x88c11282a9040e 0x14d41858301060a 0x7741918590822f 0x1e7c40b8117061e)))) (q (q (q (w 0x45e29a8301060a 0x1d3c2b3849f031d 0x63e3c2855d0c4e 0x73c5c181af06d1) (w 0x2c420e7c785040e 0x1e8400388190f9e 0xc8c5c1830f035e 0x77624e849f0aba)) (q (w 0x2c4409184d11035 0x17412187cf0e96 0x157424f849d03ba 0x73c15482230e9e) (w 0x14d408b8785031e 0x141c286850b0d2e 0xc1426a80010a0a 0x178c2f0855d060e))) (w 0x131c09883bb06b6 0x18e448940018602 0xcdc26e8d670d7a 0x5d8dca)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128657893728315),(1,104584258725185665296932883),(2,16980517099),(3,1842008533760098308),(4,128658296529007),(5,32644797429122588878479401),(6,99135717566478937183559705),(7,1490727762825199620),(8,1085498367181136041),(9,13825851550),(10,15704498285),(11,6641557535447248461973),(12,1044962120230682792),(13,905316444572688534),(14,180876240035876),(15,9445818456957162692761),(16,2804202365919269502997),(17,22971509232241996432949276),(18,9335137999664214417616),(19,37783101291041914108698628),(20,76473450493249244173508768),(21,8892344074404199923865),(22,40135731519513),(23,1787965339641208836),(24,17114652897),(25,127007083274393),(26,140203236532425),(27,1139539364021264495),(28,110513066680473),(29,1085491216932651161),(30,2535581007851443782699451441971204),(33,145138219417609),(34,9408897950511454011578),(35,145140367032329),(37,11275534473),(38,13423018121),(39,13423149193),(40,2877989338365145890834),(41,1085491220020011161),(42,1085491218744803481),(44,132506252353719),(46,626470506366937857970289467561),(47,139104127639741),(48,68726725337161),(49,98966986522773),(50,1071983719806976183),(51,14093884482249371795486),(55,13691617436),(56,120959836307546),(57,9445818464107209760937),(58,140202833838233),(61,1080956278068961333),(62,222656339492894),(63,72846488553457669969150128),(64,126034685965259664494182404),(65,1071986469458370723),(66,106664910143639),(67,8892371076208338976932),(68,131957099847791),(69,8486403103245489987743),(72,140201625723033),(73,123708951158937),(74,140204713058487),(75,918842637423018149),(76,1085478022457639065),(77,815246651652620424),(78,104584111083674133139611714),(79,11476992165),(80,9445579739237602009241),(81,13020446739),(82,1252017190694215701),(83,2089201),(84,972878685253345428),(85,89620667891861),(86,227055460114458),(87,1346612574749343748),(88,127242468005662085500534803),(89,574473698879455158262861996185),(90,10403119253),(91,2089050),(92,873787398487720084),(94,1085494518890438839),(97,3984938122717423902745),(98,208915598319661),(101,10182836931263069331474),(102,873787398689071253),(103,873797844385079445),(104,1135013769598181525),(106,8892344068355275432072),(107,873801142919979098),(108,1878059875398541362),(113,1252017190694215698),(114,208915598368813),(115,873787398823288983),(116,8892371088305114390681),(117,1058472919515340958),(120,106663500832919),(121,3615931166605556752409),(123,138554573168797),(125,123159329726664),(126,572019282264440900),(128,84626873656075871471214600),(129,9371981919625543401554),(133,59485244978699422754125032358682968068),(137,14966702170),(140,484616424981911408774748528937828031356932),(144,22971841336692315527487492),(146,8892344056810604667033),(147,87421711769690),(148,11437233557518980227103),(149,102814874558554),(150,1387138925356982297),(151,102815008776282),(152,2080894),(153,123709555138719),(154,14020088505350134079525),(156,114861087508179586424184885),(157,4612149929325208494084),(159,539067419000905798761328439263165797466151),(160,10330451431642890444808),(161,14499703851815465615364),(162,1396148323836420118),(163,8892344056810403397785),(164,1687739),(166,76473229073771915504124092),(167,187475256156251),(168,130857656000717),(170,56630352355378),(173,1630372891680661578),(174,210015244001311),(175,2170443155347414701820859834843140),(177,76473450493249244576219324),(178,123156108107928),(179,9335137999664952705249),(180,421967250374600800490186235372971686567940),(181,534846318811117921241675260040),(183,12483739699),(190,1585320401456832537),(191,1297054836638056472),(192,76473450484242045321576608),(193,8389492804),(201,56078381670437),(204,1342104577746755623),(205,14966964398),(206,22817759300),(207,13208440770558865891363),(208,72846488553453821007102113),(209,1062978718233215141),(210,1139543212916842721),(213,1752110270291730462),(216,9408924974859540881584),(220,10773132750418941878306),(222,8634121188616904990914),(223,71335294173754012357468323),(224,67102799399473753663676567),(225,519972560380917442776841152380470275883012),(226,1085498367852109997),(227,255039224581488759049782706180),(228,572025879535534140),(232,38387563989156953713926185),(233,1612358492499599401),(235,2072628),(239,255039224581425708654999519236),(242,17181958379),(243,129208119910569),(244,17114833131),(245,16926990841646643236995080),(246,127007083389081),(247,8523395661787611512982),(248,17114833127),(249,1747438439814627332),(250,110514274680990),(251,277323052425806766473933455364),(253,2064508),(254,1603350193733214249),(255,127008694321353),(256,1053954476615459010),(257,960752695830319249152429752324),(258,58488607920744742241535448699868749828),(259,1769956437951479812),(261,5192893576766296567811674495852569),(263,8855509139098915356857),(266,70125077068540675383148708),(268,2878016373708953075742),(271,4685936919366425239625),(276,8523219974667194769432),(278,8707782039930974535836),(280,1058458074095050908),(282,60148118273448660601217032),(283,8781713157804248031390),(284,60149798141751235799932432834730622980),(285,1058449279075770522),(286,1783467236833591300),(287,1823999633479925764),(290,37783101322572609460879364),(293,224855362748446),(294,230905965535335),(295,9335137992517120098464),(296,38387453497865138430500917),(297,130857655943341),(298,112162870960277),(301,71335294173751263377039523),(304,13355929156956256428111),(305,1751961284318208030),(307,1342130966160039973),(308,1085497267669508265),(309,213860246470686),(310,131957033337000),(311,77380107739269544325480608),(312,1884262),(313,100067035119783),(314,1245208),(315,217708537167902),(316,130857454854339),(320,8301926641564237709462),(321,13577312605488443400233),(322,1369121227842879528),(323,11437661400033671946278),(324,14094681636423095124008),(332,1724930340436983834),(337,123708548432030),(340,215509513912350),(344,123159866572952),(345,68723436593194),(346,1638472),(347,2064564),(350,1873528235003101222),(351,7969898756286897660052),(352,69826371182630),(354,1751936541212688388),(355,1966192),(362,15101190345),(364,71335294362916743189946562),(367,4685968449511417856050),(376,1490998),(377,100616656699545),(378,1787965338231652356),(379,68727060783177),(382,833265998702641304),(383,1769950939722170372),(384,1917034),(385,520005961291140097540557307170299260108855),(386,5),(387,1835104),(388,1376296),(392,13825958071),(393,1823994135250616324),(394,6287821823396858951391669190328338),(396,8892389113150460780705),(397,16175194211),(398,2877899259225504448536),(400,1144046259231162536),(403,1414232549655805978),(405,139654890127590),(409,9335115445928258248868),(410,61146779990770796011112817503074746372),(413,918837140468916378),(414,15385025941027131113508),(416,13691756725),(417,3984938117768413618217),(418,1139540463198109877),(421,1135019818724311220),(429,16913350765),(430,1638469),(431,216060678782980),(432,1612420623699329062),(434,129208120107174),(435,213860581916676),(436,216059605172228),(437,1144052851199950908),(439,1039986903416344969218399502340),(441,13171889559833364226146),(444,310777513829957650),(448,1917027),(449,1486237360290619461),(451,1468225710895726663),(452,127008694149215),(453,1040454674124308630),(454,1860088912900014162),(455,100067639099449),(460,905332389773066393),(461,13577312605487772573765),(462,141304224637103),(465,1603340847549096009),(466,15101321399),(468,255037713608641146354984435716),(469,8892393620048757522607),(470,13423386818),(471,486433844631994388),(472,122059347935322),(476,8154307658476785270941),(477,16108044397),(478,1468229558850871362),(479,13503521126143666995231),(480,1787979085415464964),(482,132506654990537),(484,9372026983113165430979),(485,68623626614880074489707731238575890436),(488,1035941177416278210),(490,31132902365903947156406276),(492,1751970081485447198),(493,6815701749346197538292087801585689),(494,999920077112557658),(496,1044962120969011358),(497,122059818082454),(498,213861655527428),(499,122060556288090),(500,1747458785141817348),(502,72846082662024456281907353),(503,576943232097481940411245297800),(505,72544109475045882166034568),(506,1630414674062090347),(508,918833841128571028),(510,1058458625595957434),(515,102761498878616598374268932),(516,113813212455002),(517,1139543211977023657),(518,7969898756287098986646),(519,13134568225869362593810),(520,129206375243866),(521,9445818463007362638025),(522,129206509461594),(523,129206240960602),(524,927853687049044059),(526,77380107905922524700541085),(528,14315177857138872139851),(529,1486240109874995269),(530,72846340934455336969306265),(532,123708951306390),(533,14966972506),(538,123709890863194),(542,139103322218586),(546,123709890469978),(547,15101321306),(548,4685981960860928368719),(549,210015244394575),(551,2576101250941131395784070798860322),(553,9445818464107210006697),(554,229251932921891),(557,5192925804921383840136956517073072),(558,124835942883488859645296644),(559,999917878357901465),(560,59380540858441),(561,129758144356522),(562,123710025097306),(564,123710024704090),(565,127558852796623),(567,14966579290),(568,139103053652058),(571,139103053258842),(573,122610379219034),(574,8781690601870007148695),(575,873787398823305306),(582,960749069052707266935260413956),(585,22971214034791723016847364),(586,1080978823360118984),(587,122060555894874),(588,1080987069898670280),(594,1008927826257346651),(600,1135028615823720539),(609,122059683864726),(611,17114677357),(613,27506124898046812728033284),(614,56221765798940719293644882),(617,28186763358),(618,16979025971),(622,9335137999664952697001),(638,139103322218668),(641,25503285373),(649,1085495069048758430),(652,17114685665),(655,69122147965480291470022703284410793988),(657,1148557009375469751),(666,1474612),(667,1139540463198109900),(671,8486515705882168803478),(672,9445809449759787311264),(674,1860040527677186101),(692,12101392913613734617113),(706,11437445226701466705945),(707,130857454854351),(708,14462819373070820950046),(713,72846340749793457857699976),(722,72846562344933713190977710),(727,8389533769),(728,572025879401316412),(750,1612350795918270511),(756,1603343596663513133),(761,13245203628476823126052),(763,8892389116999288594608),(765,227057674756187),(769,138554573168874),(772,13355938164705535516714),(780,132507192090782),(790,123709957791897),(804,3984978655114070253621),(807,4685954936510895005737),(808,140754603040999),(810,3800398614489746284564),(811,13577366650333441040457),(815,9445746396615688134809),(819,3615931166055868063782),(821,1058449279075852442),(822,72846599242925462586622112),(824,9445746397715199762592),(829,9445746379021354344601),(838,12544155302679160463397),(840,237501088940082),(846,8892402629997261234345),(849,633898146602654643219580125360),(859,1751943140833026114),(869,1585336894332592153),(875,127558852739273),(889,113812943855769),(893,123709957939398),(898,1914091971288031279),(905,15100993689),(906,3318025),(910,106663500783767),(912,1950087777454571539),(914,123708883976353),(916,16040706199),(917,124825206662251983023669283),(918,9445818436615727816864),(920,127243058301481241373081635),(921,3252501),(924,3252503),(927,3449113),(928,3514649),(929,3547417),(934,233103042428978),(935,231453774987314),(939,235302065684530),(940,3514715),(941,3547451),(942,3383643),(944,3219749),(950,3449129),(951,55617229322867031479206024),(952,25502392433),(953,3219755),(961,3416373),(962,3449141),(965,3547445),(966,72846562344937012799799465),(968,3449143),(974,3416379),(977,3416411),(978,3219773),(982,229254751731762),(983,3219787),(984,3187015),(991,3481929),(992,3514697),(994,3187019),(995,27649523732),(997,13208440770560141156425),(1003,99141657449598617896943640),(1005,1523770),(1006,3449173),(1008,441402794818551833),(1010,122059280867481),(1011,14094924830806597451855),(1014,1711436585461309493),(1015,77380144848943669944098985),(1019,3514721),(1020,127558852739270),(1022,3416421),(1023,3449189),(1029,8892344075504718577821),(1033,3383659),(1034,3416427),(1036,3481963),(1039,3187055),(1044,3481969),(1046,227055728476210),(1047,53881573244978),(1049,127008492945615),(1050,8781690621113876734121),(1051,186922480082973),(1057,190221820583962),(1063,572019282465882192),(1073,4685968444013859700768),(1077,1062978720179380399),(1078,8892344074404938490016),(1079,210015244607591),(1081,11437233557518980210713),(1083,441397847016226841),(1088,77380587593332631518388400),(1089,1139541563380555949),(1090,199567937781810),(1092,1387139475112747028),(1093,72846082639502610794053768),(1095,1687735),(1106,131957099831405),(1108,195720318378052),(1110,1603407919570575428),(1114,13355951675504417628234),(1117,1612358492768493606),(1119,563009333626626098),(1120,195720318378057),(1125,1085498367852232860),(1127,8892402629444485013660),(1129,195720653922377),(1131,1711436585125765173),(1133,1720444883556900943),(1137,127005875314841),(1139,11437954155450196230199),(1143,72846488539946319787458718),(1145,486442641329258546),(1151,132507192058014),(1204,5192925804921273150664215358734510),(1208,15101321390),(1209,1085482422651699358),(1249,118760544854169),(1250,1085496718316200105),(1251,3121509),(1252,68727060709449),(1259,139104127639708),(1260,3383607),(1261,1044962122109862046),(1265,131407411994782),(1271,1071985916615409820),(1277,3481957),(1278,486442641933279282),(1280,3481959),(1282,33249408106535627784601638),(1283,209465488711771),(1284,1630363545428901930),(1286,16040648862),(1287,127007083274403),(1288,1630371791967707210),(1291,1630365194897940522),(1293,14832672962),(1297,195719647010852),(1298,3383655),(1303,126456052408487),(1304,4685968444563615531058),(1306,9445818456959310561487),(1312,3383679),(1313,13171227499348166475801),(1315,2089166),(1316,3416405),(1318,24785488329540690105483284),(1321,187473981096004),(1323,3514709),(1325,16980213949),(1326,4612172458870298001482),(1330,33249260510079333622497321),(1332,37782547794123217376264218),(1333,3416445),(1334,1711436585461260333),(1335,4686036005156035502171),(1343,139104396091548),(1352,1612358493171146790),(1353,196819494158374),(1354,196819964190790),(1355,1612358493171146822),(1356,3121493),(1363,1071986469458272429),(1366,69827377856606),(1367,495455339551465542),(1368,69827377897566),(1370,227057674862686),(1371,139651869786294),(1372,132506722296015),(1374,441397847150469145),(1376,463915846495297589),(1379,77380144848956314797605033),(1380,227065191194718),(1381,127007083143318),(1383,195735887355940),(1388,9445746396615687798937),(1389,1135039063399334109),(1390,8892375605650046607528),(1393,1139534415682797725),(1395,70126220762173494508462216),(1396,1603343596931948585),(1398,69827377873004),(1399,69827377872956),(1401,1663173),(1402,8892344056810604724377),(1403,23958536260),(1404,59380540784713),(1405,1071983718196175011),(1408,100065961246871),(1410,25502392427),(1412,126457461932231),(1413,130857387499689),(1414,508967238213836873),(1419,4685968421471253839910),(1421,9445579743086698168480),(1423,13577366650332568428592),(1424,13577312605488510935113),(1425,1144045712696983711),(1426,209464213651492),(1427,1612358492768493638),(1428,486442641329111076),(1429,210563725279268),(1430,486442641329299476),(1432,945879890288338208386951086135),(1434,1044962120432017571),(1437,1720444884228071518),(1438,22817759305),(1441,25502916733),(1443,1612349146650828835),(1444,132507057873052),(1446,3449191),(1447,197370860888167),(1448,1612349146650714147),(1450,33249260510079333622521897),(1451,132506654728361),(1452,1585329197751713865),(1453,13208364209366475661353),(1454,11363446580124630417433),(1455,1630365194897940554),(1456,441397847418904601),(1457,1603340847884443689),(1458,1612398075589779559),(1460,8707921659766498492578),(1463,139103322218685),(1464,1927594522087743541),(1473,1387141124380196893),(1474,1071984270166532259),(1477,4685981958111276711986),(1479,1477242806694649926),(1480,22817611796),(1482,3357559653234397970457),(1483,1657393389933281360),(1489,563012083211141200),(1490,9445813953359414624415),(1493,1153054011597389999),(1495,15705358435),(1499,53881573285924),(1500,441397848358428713),(1506,14497136735),(1508,1720444883825385566),(1510,127558852591727),(1513,12080865429),(1514,486447589735604274),(1517,210015244525599),(1519,208915598319645),(1520,1040440927007817886),(1522,65289410679062857581273236),(1523,8892344056810403340448),(1525,9445818463007429746864),(1530,8892393622246505341086),(1533,1396148323836420134),(1534,14499618266382263214146),(1535,130857387499686),(1536,195718640074773),(1538,4058747612061388652585),(1539,22817685581),(1540,127008492822678),(1542,210563054059570),(1548,1008921229187940551),(1550,4685954936513512489010),(1551,572017632728563750),(1552,13208440772759499759657),(1553,11363460092572981370921),(1554,1585320401457225801),(1557,122060287697049),(1566,1715924790650994720),(1568,210015244656687),(1570,4169446090902021226537),(1572,1612398076529352807),(1573,25502392397),(1574,210015244656743),(1579,1085496718383702214),(1580,1720568580225638479),(1583,130857387450534),(1584,12101424440460393652249),(1586,1387141124581662749),(1592,195720318099492),(1593,4169459615997574783049),(1594,229256563482677),(1595,22817759252),(1597,15348663916668605882418),(1601,9335137998565172445353),(1604,229254751510547),(1606,1715930838233284644),(1607,132507124949193),(1613,972878685253345416),(1614,1603350193397932105),(1616,4169446102448839639090),(1617,633897843965326331745379377305),(1620,208915598368797),(1621,572025879535247413),(1624,9445818463007429755053),(1628,1720444883959636011),(1630,4686035998008068759605),(1632,186923084062745),(1646,13356357002219727183975),(1647,229255489929266),(1648,132506923622601),(1649,229256563671090),(1652,34156102471260893585268777),(1653,122060287893705),(1658,107605761446326966176481300),(1663,68727060840516),(1665,195721459228708),(1667,1585320401456848921),(1669,3984938117769621577753),(1671,210015244574767),(1674,70124486750212318741995656),(1676,94569275646117),(1680,131956429430987),(1682,195720318345284),(1684,99140772681492845214572614),(1685,103366643802266),(1694,563009333626552370),(1695,1396148323769171990),(1700,28455198830),(1701,1139541563380416668),(1702,27918327918),(1707,8389484612),(1709,68726658228297),(1714,13691756731),(1717,15503777975),(1719,13825925301),(1723,126456052375714),(1724,132506654793897),(1728,127007083389097),(1730,563009331009069082),(1733,100066833784994),(1748,1612349146919657510),(1754,8892402629996791333040),(1757,130857723322543),(1758,15839617199),(1763,13577366650333441122352),(1770,129758144315567),(1772,1139543212715376827),(1773,9445818463006825767088),(1786,1085491220154286233),(1793,11544002637),(1794,1414199006430928938),(1796,13356357000570459742306),(1802,9445818456959444811977),(1803,1085491220154228889),(1808,9445818464107142709421),(1810,110514274754741),(1815,8389410893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1374604817111fd 0x8b4184811300ba 0x11dc23881a9036a 0x104c0a441179bb2) (w 0xe3c0e682d08247 0x295c1a6840705e2 0x288c3fd880313b2 0xad41ae805d0612)) (q (w 0xc1437281170246 0x17842ae85d70a6a 0x43ed83010bc6 0xd6c34b83bb06b6) (w 0x136c2dc86c8822f 0x126c3a787e910aa 0xc1c09885070aba 0x45e18084c7022e))) (q (q (w 0xc1c283849b1839 0x63e32782f08247 0xc042ae874f0499 0x131c098811704e2) (w 0xf545a788ba839f 0x143460f41dd860a 0xbd409f4223860e 0x214c40a822303b2)) (q (w 0xc140ee850d0d92 0x157409185e3060e 0x25a209fc49d093e 0x7763728297069e) (w 0x664504844d164d 0xc140ec82f50eea 0x127c00482710602 0x205460f8131093a)))) (q (q (q (w 0x1b2442a8853169a 0x178c183813f0a16 0x2413880010602 0x73c2638131022e) (w 0x4fe1a682f0822f 0x45e00087db022e 0x4fa0ccc47100dd 0x45c34b85350536)) (q (w 0x61ad80010fb6 0x1b02056c0ad0fb1 0x45e34785070532 0x70209fc50709a5) (w 0x70661584b90fca 0x125a0ccc4770331 0x85404341cf8226 0x11bc2894087852e))) (q (q (w 0x6f200cc01915ba 0x8561d884970862 0x88e3a788551971 0x88e11180a70261) (w 0x13f414a81b1148d 0x4c20d8c6ef0d7a 0xc7c0f981b10356 0xc5c187813d023a)) (q (w 0x178418285d70446 0x2154348875b0bc6 0x60209ec49b0e9e 0x1af422381b186e2) (w 0x175c1c0813d087a 0x1bbc0b787db0602 0x80209ec0010776 0xb8416942018722))))) (q (q (q (q (w 0x88e26280db04ea 0x12da116c2e104e9 0x37d2111c4bf0446 0xd6a121c341091e) (w 0x2fac0a4413d827a 0xcdc35e84fd052a 0x376c111424d8dce 0xd4400985a5141a)) (q (w 0xa6c3d6878f069e 0xeec29a84fd052a 0x1b9c34b86bd0702 0xbc400085d7066e) (w 0x4f400a81fb0936 0x97612e82268533 0xd6c1dd843d1bb1 0xa6409e80010bae))) (q (q (w 0x13142238552827b 0x122423285548533 0x4bc234849685a3 0xb86168801285af) (w 0xdc600083a50279 0x122431c802506b5 0x2dbc1ad43918002 0x175c0d8835a880f)) (q (w 0x420383710002 0x10d4222806e8363 0x158c2a287c6880f 0xe4413a8271018e) (w 0x223c29a82ef0fb6 0xc0458d837d069a 0x126c09e81b10dde 0xd6c27e8295087a)))) (q (q (q (w 0x126c5b043918002 0x9d41a687db03ae 0x23fc1388563031a 0xe442a68163030e) (w 0x4f4180835b087a 0x4f60d883710002 0x1bbc09e86bd06b5 0x60d885d70002)) (q (w 0x15a41848293158d 0xecc25387df0f7e 0x4cc25f82750a92 0x3d405e82b50c5a) (w 0x166c6308308827b 0x1a1434087bf08da 0x23fc253828b0fbe 0x18b409e82750026))) (q (q (w 0x1b8c05e82b506ba 0x4f621e849b09fa 0x1a603680690961 0xedc25b84c10569) (w 0x126c1f341638766 0xb941a285348363 0x46c05684a68517 0xd6e17a87d4815b)) (q (w 0x1c21b8c0010775 0x296c05043918256 0xa5c64185ff14fe 0x42c54b43bb8dca) (w 0xfc462481308217 0x12bc24d8395016e 0x13f42ac441b8952 0x13245f244318dce)))))) (q (q (q (q (q (w 0x121c47780b288af 0x121e2d38297011e 0x9ec059863901d1 0x9ee04c85a7052e) (w 0x1c45798d2107e1 0x131e264810f17a6 0x12e200bc063002d 0x66c0c044d1898a)) (q (w 0x2dbc2478ab71756 0x296c1a4833714fe 0x10441f3419b8dde 0x105423283e689af) (w 0x102620483e689bf 0x282270c4150b99 0x96433d44e38692 0x3b400d42598522))) (q (q (w 0x107421c806e89cb 0x107627e86e70862 0x6343738259098a 0x33420b807089cf) (w 0x336095823b02ae 0x96430384390861 0x29ac09c41578dce 0xcc19541398ffa)) (q (w 0x96625a84968477 0x132400d84c702d6 0x6e0c48049019a 0x141c5c5803304e1) (w 0xc1c14d80cd8936 0x5ac23b801a82d7 0x14d416e89d700be 0xbc4098823b058e)))) (q (q (q (w 0x1eb46a6401b871e 0x3c1c1416b8536 0x34942b9815b035e 0x112428f87fd102a) (w 0x127c24e803304e2 0x175c007c3d3060a 0x2241c0816b0936 0xbc41c7801b0602)) (q (w 0x6e09882c70a6a 0x55e0c681570c05 0x284571828d12e1 0x28637389d700be) (w 0x6c26781570476 0x156c45f401b871e 0xa3605b865104e2 0x5e5f280170819))) (q (q (w 0xa6c0fd83770519 0x132400b428d8a6a 0x175c07b828d002f 0xb741c7801b05e2) (w 0xbfa146c01b03d2 0x1ecc16781190e42 0x2741b08b470ae6 0x1fec3ac83a7073e)) (q (w 0x1a444798ca11012 0x126c06c882d0eae 0x9c4307829b060a 0xe040f8809d858e) (w 0x2dc14683010c06 0x175c17883d30036 0x16bc0fd401b8a6a 0xc02146c2c70233))))) (q (q (q (q (w 0x175c1468bd503d2 0xad417885350536 0xc02167c0b70036 0x1b9c50b867b00be) (w 0x1984183827f04be 0x215c40a88291642 0x175c30f8c4110a6 0x29243468c7080bf)) (q (w 0x27240fd427f8ffa 0x107217fc2b5058e 0x13140ab82ff0bfa 0xd7413f42ff831a) (w 0x6c15a85350bae 0x1c3c1ae87d684ff 0x2c845ed861d04d6 0x9fc3dd882510a6))) (q (q (w 0x3e42eb81f900be 0x4c417f830708f2 0xad4163838f059e 0xad416381190036) (w 0xd7467f405f8036 0x6c14682b48233 0x10c3d8870e84ff 0x1f045c783df077a)) (q (w 0x15c430b861d1006 0x11e41ae849d18e6 0x1a2c13f84e7060e 0x175c1c781f900be) (w 0x6c15a82c701f2 0x20ca00dc2cf0262 0x4d42bc405f8a3a 0x215442987ff14d6)))) (q (q (q (w 0xbc41168534826b 0x345412b821a845b 0x138a13fc0490b4e 0xa3614b8a7f0dca) (w 0x6c14b827f06b9 0x9fe16e838f045a 0x12bc34582bb0aed 0x211c3ff87dd094e)) (q (w 0x7ec29a85d70d5a 0xe3c116801b051a 0x10f435e401b84fe 0x544218427f8dce) (w 0x9ee13d807282a3 0x1d3a15dc97108bd 0x19c08f84d906be 0x1ba0b0c1610552))) (q (q (w 0x17340e282cf8822 0x1af414884fc838b 0x121a17fc6e70cf6 0x8b2046c0e9011a) (w 0xb3c2e640e98066 0xd862cd8bea859f 0x2c7a1c1c64309c1 0x124c3be8077050a)) (q (w 0xc72142cc25040e 0x31045ed86c10c3a 0x3e40fc828487bf 0xb1c15a8307060a) (w 0x29ac4148a6d0fee 0xf7c429885710b2 0xc1c0fd82c701f2 0x17ac2f68492850b))))))) (q (q (q (q (q (q (w 0x142c18e861f15da 0xc1407c82850a1a 0xa1618381fb058e 0x1f43bf8289163d) (w 0x290462082b50a16 0x20a452086c5058e 0x2f7c0bc88491082 0x7ec0fc828500ae)) (q (w 0x30f45ef4179860e 0x1ab45ed803c850b 0x18745358a4114da 0x218c3f987f10c3e) (w 0x1b0201ec2850a7a 0xa166208bdb0b12 0xf2144c61f0b11 0xc1c23c81fb060a))) (q (q (w 0x1f6a01ec2c7056a 0x874159831d8292 0x2242e685cf082a 0x5221efc5070c1a) (w 0x2bba20ec5cd082a 0x17ac2f68207065a 0xad423c83051746 0x5e401e83df058e)) (q (w 0x4c4183838f045a 0x10e600d853503f6 0x20a416386570569 0x10e41548c4110ae) (w 0xf4286850b07be 0x8b41c7830702f2 0x7ec16385350036 0xd7409a403d8262)))) (q (q (q (w 0x14d40fd85e50d86 0xaea09ac131058e 0x211a0bcc4c510d6 0x361442985b102c2) (w 0x1f6c63a83250fda 0x1794262805f02f2 0x185c30f861d04e2 0xf429981350112)) (q (w 0xc1400d822d0262 0xb1c17885350536 0x2cf405b403d83f6 0x235c42387dd056a) (w 0x1f6c0fd82c70bca 0xea202fc03d0a6a 0x2d1c2bf857d03b6 0xf41a9805e826b))) (q (q (w 0xbc45608534807b 0x17e05b82b50936 0xad417886490a69 0x19440b0c30106e2) (w 0x9c20bcc6d3016e 0x17e01e817900be 0xd742f48b470101 0x215442987ff169a)) (q (w 0x14d418282f1189a 0x4c416382710c2e 0xe6c257408180be 0xaee286813482f3) (w 0xe6e20e86430291 0xe74009816d039d 0xff41d641cf8706 0xe7652d84110882))))) (q (q (q (q (w 0xea618080891619 0x17c09882c7056a 0x12641ce86bc875b 0xeb41cd8383039e) (w 0x14cc040803d0036 0xe5c2288bfc839f 0x2cec36082850742 0x1e8c52084a709b6)) (q (w 0x1fd43f987f10fba 0xa16283849b16b2 0xda41eb81af0039 0xd7c25f882f0766) (w 0x2f6c073835d0512 0x11ec11780a30026 0x18342e685cf082e 0x11e414d8305045a))) (q (q (w 0x6c148825b0706 0x11c452d847700de 0xad429a8285071e 0x3004257401d85e2) (w 0x214c3ff87dd19be 0xd74361884f10aa 0xccc6a581a90c1a 0x14d414d801b071e)) (q (w 0x28e15a847905e2 0x1e7425782b9061d 0x39e42a88530fba 0x39a00ec01d0d85) (w 0x28c10e801d06ba 0x6c1c181490fb6 0x11dc238806f0536 0xbc415a8535050a)))) (q (q (q (w 0xad414281cf0752 0x4c41638081007a 0x63414c401d80be 0x6c17f8b6f0dce) (w 0x42202fc38f045a 0x2da4009806302e6 0x10b424181611baa 0xd2416e85530862)) (q (w 0x2dbc52d8337068e 0x634373838f05fe 0x17c262822d0036 0xf400e8307045a) (w 0x197c2458a5a803b 0xf637382ff16de 0x8b41c780330039 0x18c1f7821680bf))) (q (q (w 0x68c2e98b69145e 0xcdc036806b0092 0x27405b40818d7a 0x183c1b8884f0262) (w 0xc041388563058e 0xb7402f8081013b 0x11b41e9853505e2 0x8b400d803d1a42)) (q (w 0xbc2040c01d071e 0x741e98535013a 0x2040c280131baa 0x11b4690848100be) (w 0x8b400d801d007a 0x7a4098405f871e 0x2dc43ac84db0a0e 0xc1c208849b0ab6)))))) (q (q (q (q (q (w 0x2d941f8408187f6 0x22d440b8b4d0992 0x9c4040830106e2 0xf402482c70a6a) (w 0x1f6c1c7822d003a 0x11041fd86bd066e 0x74019801b00be 0xe3a02fc38f045a)) (q (w 0x1ff428f408181d2 0x23cc692849f093a 0xc1418083710c1e 0xb1c17885350536) (w 0x2762ad801d07a6 0x8441f5837b17c9 0x2da45178063042e 0x9c404e81a30ba6))) (q (q (w 0x17c1ca842f0102 0x8b400e804905ba 0xcdc036806b071e 0x12a202fc01b0d7a) (w 0x1f6c11282210042 0xdc42e187d90936 0x48c09840638802 0x205c45a806306a6)) (q (w 0x183c2b1874f105a 0x14d414d830106e2 0x11c424d841f05e2 0x141c5c5406d84e2) (w 0x14d414d83530262 0xf418382c705e2 0xe3c116801b003a 0x4c428381028103)))) (q (q (q (w 0x6c00e803d060e 0x2040f4838f045a 0xf4163827100da 0xe3c116801b003a) (w 0xcc02f84710936 0x17e1c7822d003a 0x5a036ca2f0edd 0xb74035808186ee)) (q (w 0x17c116838f003a 0xe04044816a80bf 0x2cea035c53505e2 0xa6c1808381181a) (w 0xc1a04ec2f10a6a 0x23c0a440a3819a 0x39e2318148819b 0x40c06684630025))) (q (q (w 0x27600d86bf013a 0x1f745a68c010835 0x218c42a846d0ffe 0xf4183809d0d82) (w 0xb1c30b84c91936 0x1b419981a904e2 0x7402482910066 0x1bc00d82dd045a)) (q (w 0x2761c7805f08ee 0x6ec04e85050381 0x5c03681770666 0x1bc14880330992) (w 0xa6c16e80a308ee 0x12416382f10a6a 0x8b400d801d007a 0x115a036c05f071e))))) (q (q (q (q (w 0x2dc252818902a6 0x1b4098409d807a 0x6c00e82dd013a 0x1b602f838f045a) (w 0x1ac163849b001d 0xc041b883810112 0x8b400e853505e2 0x1af43698131071e)) (q (w 0x6c02f8a5b00da 0x10546de801280d7 0x141c1f384c91936 0x27618380490a0a) (w 0x10342638bd304b1 0x1240408189057e 0x126c5c540498992 0xcc13880490103))) (q (q (w 0x4c4035809d058e 0x296c03686bd0da6 0x6c16e803d00be 0x7417885350536) (w 0xe3a024c22d071e 0x1afc00e822d0476 0x54c00b405f8092 0x133c0c68be500ea)) (q (w 0x1ae0c284e4802f 0xc1c019802704e1 0x17c09880b7002e 0xb1c00e804903f6) (w 0xc14116838f05ba 0x7846bb401785e2 0x2342d380990166 0x5c14b801b045a)))) (q (q (q (w 0x4e46a6401d871e 0x418085350ac6 0x4c40048271002e 0x12dc08284be8093) (w 0x52409183b30856 0xcdc17f837d155e 0xb7402481fb0dca 0x14d414d801b045a)) (q (w 0xad41c7829705e2 0x2400b8001003a 0x12618082710262 0x290451282bb1791) (w 0x23cc454849f0ff6 0x14d414d830506ba 0x2400082b505e2 0xc0413885630262))) (q (q (w 0xbfa02fc307002e 0x7ec02f818d0336 0x5c00d822d071e 0x2402487db1956) (w 0x126098801d0a6a 0x23fc394852109a1 0x166c14b869d084a 0x141c24d82de80bf)) (q (w 0x10dc0ba816d07ba 0x1a8c30688ff01f6 0x14d414d84530d12 0x166c180801d052e) (w 0x5c024805f060e 0xb741c7822d0036 0x3062036c2f10262 0x1e342c683dd086e)))))))) (q (q (q (q (q (q (q (w 0x183408885050d06 0xc946c28cbd0b62 0x14d437281fb1956 0x1b4183859b052e) (w 0x4098801d0fb6 0x6c00b804900be 0x1b616e838f045a 0x1b42cd85870291)) (q (w 0x1d61c780170092 0x1b403a835111fd 0x1fa024c0170092 0x1b662b85f71832) (w 0x17e14b859b00be 0x18343198cab0639 0x132a03ac00503f6 0x156c2f7874f168e))) (q (q (w 0x29bc3608855169a 0x271c64e407f8a0e 0x764398408d9896 0xf04315822b035e) (w 0x8fc11e807f0ef2 0xa6c2ad874f197a 0x17c40db857280ff 0x156c04687ff00fe)) (q (w 0x8aa03fc50709a6 0x71c0d7872b0ee6 0x12845ed80510552 0x18ac3a78a410946) (w 0x2f7c1b588471082 0x32f403f8057065a 0x7ec14d83050a0e 0x1f6a02bc55b043e)))) (q (q (q (w 0x16d413381c50566 0x87c1548a230ee6 0x156c42387ff026e 0x2f7c4208a4117b6) (w 0x2f7c4208a411a1e 0x18ac0ed82c080ff 0x27620b85cc8133 0x2e405d835d095d)) (q (w 0x1f6c041871d01ae 0x215442987dd18ea 0x7ec00e8535045a 0x6c04e8017000a) (w 0x17c40db8b248147 0x2f6c1548207018a 0x15c03f80990146 0x1d42ad821f011a))) (q (q (w 0x14d418282f1060e 0x7ec2da8131056a 0x12402f8271000a 0x8b400d8017003a) (w 0x84a02bc2dd071e 0xd2c12a808b0ce6 0xd4405484bd1bea 0x186431987290a42)) (q (w 0x1d62628125052e 0x1fe251811f14d1 0x1ce40e380e31a7d 0x18ac20c827706fe) (w 0x47410e81350ba2 0x1e3c18283271c0a 0x1f6c63a88090f96 0x1ce4071408b8a6a))))) (q (q (q (q (w 0x28e0e382771a7e 0x28c0ac8dbb0025 0x4d2051c4a101f2 0x1d3c05180770c56) (w 0x3e403f808b0f3e 0x1f2c3c7829b060a 0x14d43ed8c751012 0x88a03bc2b50ab6)) (q (w 0x1dc04e844707a2 0x35943ed8c750f1e 0x1d46da848f0912 0x9c402b8125063e) (w 0x12400281fb00be 0x6c11682dd0262 0xa5c17885350536 0x29c00e838f002e))) (q (q (w 0x5b41ee4017802e 0x1a24351843702ea 0x233c06b401b852e 0xdf200ec12b013a) (w 0xd0414a85f90342 0x862024c435080e 0x18242868265070a 0x36a459387e70b82)) (q (w 0x9c40048bc90ac6 0x15e1b883010262 0xbc41168b950a69 0x10541f3405f84ea) (w 0x63427d802a80eb 0xbc45aa85348057 0x93c24d82ef05f6 0x14d203bc18d087a)))) (q (q (q (w 0x122434b888f031e 0x634310807715b2 0xac52d801f0612 0x1502015c6e30ac6) (w 0x12445d580130982 0x1fe1a687da80ef 0x30845a882f10386 0x1fec5208a2503a6)) (q (w 0x286c45488f306fe 0x110c23383f1072a 0x16d41b88563060a 0x1962045c49b0c42) (w 0x1dc2a5808b04fa 0x13f401286011646 0x1b8c35f85b5087a 0x102c02583090922))) (q (q (w 0x1f6a012c2710056 0xa2c29a831f0016 0x1b8c1a286bd1bb2 0xa2005c40b0612) (w 0x29fc0d2818b0982 0x16d41b880250016 0x2e138802b04ea 0xdc42b1835d11e5)) (q (w 0x38240d840258b6a 0x22a43fd84471026 0x158c012835d13fa 0xad431085b506e2) (w 0xa614e87da804b 0x940eb868f1a15 0x9d42da83710ac6 0x10f2012c2b50056)))))) (q (q (q (q (q (w 0x2c15a802508c2 0x2e13885b506e2 0x126c2da837115f1 0x14d2012c2b5087a) (w 0x20b43fd869716c6 0x10f424d85b506e2 0x12443f783090ac6 0x9427e86010dc6)) (q (w 0x89c1c280ae8057 0x74c59385c10c12 0x2d8c3fd8a251026 0x1a5c29a829f0542) (w 0x16d41b883050616 0x1f6a03bc6210ac6 0xc24015807709aa 0x1b8c01284910fde))) (q (q (w 0x9627e86010482 0xc42015c4130621 0xe045dc40778126 0x150c09e408b856a) (w 0xa4c2cd83610d12 0x126c015808b0612 0x18043718271087a 0xae34b853509fa)) (q (w 0x22e2cd83430611 0x14d401582f1049a 0x16d41b886970702 0x10f424d84fd0c02) (w 0x59a015c02504e2 0x56411c40938c02 0x3194049860d11fe 0xc14156808b002e)))) (q (q (q (w 0x205c17887db06e2 0xe0441687810e9e 0x75c24d816f0b6a 0x94138843d09fa) (w 0x122409e402b8056 0x22e27e86010a86 0x13f430086e31961 0xac01282710116)) (q (w 0xd7457b88c08057 0x9c40158599056a 0xdc421e849b004a 0x2be415a40258b6a) (w 0xfdc1cc804a8057 0x124413c883515f6 0xf1c260863b0b32 0x17040af85c28117))) (q (q (w 0x24e2da8371060a 0x7600e812f0c31 0xf9a04ec5e70745 0xfec051c447087a) (w 0x2a640a80d9116a 0x4a057c9d7059d 0x119400940b388d2 0x33622384b6818b)) (q (w 0x35e287844d09b5 0x125a071c43d05ad 0x1aec0958d2b018a 0x316071843d14fe) (w 0x15cc2b8813706f1 0x7ca071c5d714fe 0x30c13a40e986ce 0x1de05e82b500ee))))) (q (q (q (q (w 0x4ac24b8d2b0225 0x220c0578477067e 0x2f623884d6815f 0x9c4178829b01b1) (w 0x42644285c2820b 0x125c29b812713ad 0x137a05ec469017a 0x168436b411f887a)) (q (w 0x296c0a641238982 0x47c20881ff092a 0x4d621e80a3088e 0x30624680c107c9) (w 0x328c09bcb010a7d 0x47c24b8411082e 0x1b9c21e80a3088e 0x30606084aa8273))) (q (q (w 0x3342a8842d0401 0x1b9c21e80a3088e 0x12144418430827b 0x223a0a9c1490c86) (w 0xa8a0acc3a519d6 0x2840ab41338266 0xd7c2b8403d807a 0xd444f180ae8143)) (q (w 0x1bc11980e6815f 0x39e23b847113ae 0xd441c884150025 0x55e07389d7069e) (w 0x57e20b83c90725 0x1d424b812f0025 0x55c6de812f8226 0x105c1d840e781ce)))) (q (q (q (w 0x30240758b0101e2 0x2ec1fc40eb941e 0x55e54b8d288177 0x55a0b0c4c91385) (w 0x30ac25f84c90766 0x55e0778a010f7e 0x584035835503e9 0x58623789da80d7)) (q (w 0x3ae07585a1078e 0xbec0c480d3021d 0x1f645648b0a821f 0x141c1428cc1056a) (w 0x31ec5248b9082cf 0x59c07582b50562 0xc1c1638275018e 0x59e178829b0262))) (q (q (w 0x1eb460388370181 0xc0a060c7fd1492 0x5b63c787bb10a6 0x1a2c1b383e90ae1) (w 0x1e0c22a80c118ca 0x39c3ed816d0ffa 0xcc15a835d050a 0xc1c163830502ce)) (q (w 0x14d4178829b0262 0x141c04040c1802e 0x31941b382028103 0x1e143a788290bd2) (w 0x215442b81d90ffe 0x39c3ed8c4d162e 0xc1c182855b0102 0x4c413886170536))))))) (q (q (q (q (q (q (w 0x5c17880c1058e 0x94403f40c18a6a 0xb1c30b85070936 0xf2416c40e78ab6) (w 0xd5408984b71612 0xad41588c730bae 0x39c2ad82c70c2e 0x4c406081e704e2)) (q (w 0x21da0b3c535060e 0x2f6c085416d8ab6 0x42e5208a2511b6 0x5e4632888901d1) (w 0x1f6441187810bd2 0x127c24e810b0ff6 0x31c0b383d302da 0xb1c30b830504ea))) (q (q (w 0x9c41a687db053a 0x304183813103ce 0x55c6a440e98a6a 0x185c07483550226) (w 0x79c13880e7058e 0x4c40608535060e 0x3104382885681d3 0x6bc285856f00a2)) (q (w 0x2e0c0be84af0d96 0x130c4474157818e 0x44c1ca815f010a 0x6440d783550aea) (w 0x103c1f485d706ce 0x1f643f8878102ae 0x127c24e810b0ff6 0x9d40b3816d07a6)))) (q (q (q (w 0xa742ad82c7060a 0x9c4073834d0fb6 0x304183813103ce 0x10c11a415f8a6a) (w 0x11e40898715097e 0xb9c15a83550f32 0x57c07c806b01de 0x14d42ad80e701d2)) (q (w 0x185c16681f9060e 0x4c406081e704e2 0x1db41044043858e 0x136c1f887e9007e) (w 0x17541fd8d2115e6 0xf1c5ff81cb04e6 0x278c07684ba8183 0xad426483c70182))) (q (q (w 0x141c142849b00be 0x6d418382c7015e 0xc8400b85350612 0x2a4202fc1310086) (w 0x9c40ea855b0be6 0x5c178829b00be 0xc240da8131058e 0xc8202fc5350086)) (q (w 0x10c02f80af869a 0x1fdc0be83788087 0x3f44298859067a 0x1cfc07f405f9676) (w 0xfcc0ad803f102e 0x36c58083b107f6 0x1f840b083c70716 0x16841e38275018e))))) (q (q (q (q (w 0xa6c09882c70066 0x1434028403f85e2 0x9d428f805f08aa 0x5ac007849f093a) (w 0x9c404080990892 0x5c178829b007e 0xe041b88535060a 0xc041838b0d056a)) (q (w 0xb1c09880430112 0x1e040ab840e801f 0x42c3fd87d90fe2 0xa740b6849f093a) (w 0x9c413a834d0fb6 0xc140078d8100d6 0x2c3415a83710a6a 0x10c0448301060e))) (q (q (w 0x18a007c2c70262 0x205c1d388b506a6 0x126c3a7882d11e6 0xd64178829b06e2) (w 0x183c05b85630a6a 0x9c436981e50602 0x3e163800f03e2 0xad416980db0851)) (q (w 0x41414d8bd50f1e 0xc0400b82f1148e 0x7c428c835906e2 0x337201fc535016e) (w 0x2f543fd80a31026 0x111c37d405f91a6 0x5a42278a3080c7 0xe7c1238261116a)))) (q (q (q (w 0x1d3c47980f3102e 0x9d4031849b0212 0x17c15a84c1007a 0x2a5c5488b470766) (w 0x2a43c788090bba 0xc1400b82f10536 0x2241b88535058e 0xfc09883010702)) (q (w 0x56201ec271001e 0xa7402f82b50982 0x9c401e834d0fb6 0xc041b88535058e) (w 0x204c1fa403d801e 0x27f402fc7fb0146 0xa6c09182b511a6 0xdc429a82c705e2))) (q (q (w 0xfc09883010702 0x17a031c03d001e 0xad413a88d30186 0xb1c0318d8111c6) (w 0x3c01f81310a6a 0xf41c0830106e2 0x14140a484cc807b 0x12aa02fc6fb05aa)) (q (w 0xd7404e83b50042 0x17a41d9805f056a 0x295c4fd8a97168e 0x1eb43ab874d1012) (w 0xbc409c829b0936 0x4c430b803d0a6a 0x156c163800f007e 0x1304099405f84e2)))))) (q (q (q (q (q (w 0x2f408f801280c7 0xad432a849b087a 0x9d43ed80c700c6 0x17c3898355069a) (w 0x3c01e853504e2 0xf9423a81f280bf 0x5140c980dd0cc6 0x18e0db832317f6)) (q (w 0x72c0f182870501 0x2060478365079e 0x18c06e80a10511 0x2040a487db028a) (w 0x27644fd882910e6 0x12ac1d787d90fbe 0xc1413a80c7149a 0x5c24d857b058e))) (q (q (w 0xa6c09a89fd06ba 0x4c429a81e705e2 0x17c09182b5007e 0x542031c00f007a) (w 0x2e9452d834713c6 0x63427384c505fe 0x33d2040c1230dce 0x20b44fd878b0ada)) (q (w 0x12ac3ec87df0fc6 0x20413a8063018e 0xbc414d812306ba 0x4d40f3849b002e) (w 0x3c29a803d00be 0x17d4229400f8d2e 0x199a01ec6e50c5e 0x1f6c0de81cb0362)))) (q (q (q (w 0x6941a882790b1e 0x61c2aa8181091e 0x2d5c55c89710026 0xc04012859b0dca) (w 0x7c4098800f007a 0x15dc0d4808680bf 0x1d3433389fb0396 0x17c17840638b36)) (q (w 0x134573405f802e 0x17a040c2ed11c6 0x102c040803d0702 0x17e00782970b36) (w 0x125c0c0812714fd 0x852043c187087a 0x44c1e6838b1602 0x1f842cd8b570ff2))) (q (q (w 0xbc414d82b104ea 0xf414b859b0102 0x126c00d409d801e 0x3ec3ed88ff00c6) (w 0xa341dd805d09ba 0xe04178829b013a 0x1b9429a835d0002 0x20400b805f007a)) (q (w 0x6e00782970b36 0xbc413a829b0fc1 0xe2a01ec5350702 0x25ca02ec17102ea) (w 0x17447f8687106a 0x1b9400d8033078e 0x17c007859b052e 0x176002800e8037))))) (q (q (q (q (w 0x174005c00b0601 0x4c202fc01b001e 0x17e02f803f807e 0x31c4018a571721) (w 0x418082751152 0x17429a82b506ba 0x5d41f14063801e 0x1cc641861902e2)) (q (w 0x2062d386e50bea 0xf43f0834d0051 0x2045d7853504ea 0xa600d800f00c6) (w 0x1ffc3c28c65081d 0x71c2858bc910aa 0x1c3c02381eb01be 0x31c50281d906ce))) (q (q (w 0xf624e849f0536 0x38c0cc83730721 0x1f6c0ee860114fe 0x9c40008305007a) (w 0xc0455e849f0012 0x1ca01ec1f9060e 0xa5c2d386e508b6 0x5c01e82f0808f)) (q (w 0x59424b403d8a6a 0xbb41aa837d0226 0x2ebc01e827480e7 0xf4c014819900e6) (w 0x169c372888114b6 0x2040238601052e 0x29c00d805f00c6 0x3c0538131001e)))) (q (q (q (w 0xf628686c88053 0xbc414d882d07aa 0x289445d81cb05e6 0x22a41db87fb1482) (w 0xc1415a835d155e 0x18e035827a808f 0xc04183804704e1 0x2ebc02f85350002)) (q (w 0x3c372828d00c6 0x6c02e8029006e 0x1a5c00780a70262 0x6e2348086801f) (w 0xa619b80c504fd 0xd6434b800f015d 0x113401e81de806f 0x15fc2e0849f093a))) (q (q (w 0x2894409882d152a 0x245b187fb1482 0xa74180830504e2 0x11bc23f8214807b) (w 0xf1c1f08019166a 0x7ba00cc3c50b32 0xbbc16d888f0856 0xb413a80ef06ae)) (q (w 0x1f6c01e8019056a 0xc1c0078309069a 0xb601b80050002 0x245b18ab50ff5) (w 0x1f84114403d84e2 0xc2414e803d0936 0x141c0028001001e 0xdc183802d00fe))))))))) (q (q (q (q (q (q (q (q (w 0x404a81308003 0xdc00285350702 0xcf415e40018d2e 0x23fc1e785950396) (w 0xa6c00b83510292 0xc240da800105e2 0x9c41c08535001e 0x3c18483010c9e)) (q (w 0xb600082f10a6a 0xa0c44480c90669 0x209428580510f16 0x1b0424f849d100a) (w 0x2ba4595833d17b6 0xb1c04481d1188a 0x6d414d8307060a 0xc041c083710612))) (q (q (w 0x4a429c40378262 0xad405284730a1a 0xda40108acb0e6e 0xb0c0e680db04ea) (w 0x2fec0a2812d1846 0x20143c787f30f16 0xa6c1828573067a 0x1f6c1a1849d036a)) (q (w 0x193c1388037005a 0x5c1b883010702 0xbc4183800f0612 0x8609885350002) (w 0x8601080050085 0xc241b883810685 0x14d400082f1001e 0x2dc369849b03ca)))) (q (q (q (w 0x185c60240018042 0x634b80008043 0x62c016c2d1111d 0x10f4373827f14fe) (w 0xad40298274806f 0x1fec3c08a2316ba 0xf60da829d0a8a 0xbc2021c37100ed)) (q (w 0x1f6c02180478686 0x40058025007a 0x126c1b8800f0612 0x148c023403d8602) (w 0x10e00783090002 0xad45ea82af1659 0xf4172827500a6 0x126c0218131004a))) (q (q (w 0x14d400783090002 0x9d2012c30106e2 0xad426288c11486 0xc041b88c8f027a) (w 0xa740078309036a 0x2c47f80290fb6 0x400d80b70262 0x123c1d582e08053)) (q (w 0x9d452d86bb031a 0xa400b82e5006e 0x10f400d81310016 0x14d41c08025016e) (w 0x4373800f0612 0x1fc1784005800a 0x2ba43fd83430a8a 0x28a005c00f0612))))) (q (q (q (q (w 0x56c1fd800b0936 0x1fec40983710002 0x3c184830115d2 0x41c0803f058e) (w 0x2a9a005c0050a6a 0x3c03d40178c8a 0x2c28c81310a6a 0x53200dc0050002)) (q (w 0x9b4107846b08b2 0x62c00785fd04de 0x1b9c19b86bd13ae 0x54a012c1490c86) (w 0x9c417e8025099e 0xa6c010818b04de 0x1af417889d70bfa 0xc2416386e7069a))) (q (q (w 0x14640988535001e 0x8cc231400f866e 0x52400784fd0d72 0x1424d801b0fb6) (w 0x223a007c0010016 0x4e200dc001023e 0x4007801b026a 0x634b800b000a)) (q (w 0xada002c44703fd 0x111c25c400b8002 0x156418c8970801f 0x6e26084911c2a) (w 0x760958b490039 0xaa4144844b172d 0x12442cc867e8043 0xa61a78970804b)))) (q (q (q (w 0x175c00a862f0d39 0x1b400a40378b36 0x239c362403d8bae 0xec201fc9d91482) (w 0x34ac0a48113082a 0x17c40a14043803a 0x14e00081fa808f 0x2b6a02ec0010655)) (q (w 0x407b405f8002 0x1ae00080d080c7 0x1a2036c0010961 0x166c01e40018002) (w 0xd940a4403d852e 0x1e32034c34d1b16 0x7dc29e40739692 0x169203bc07902f6))) (q (q (w 0x52203cc08f0c66 0x2fd4042407b9572 0x2c2420b84bf01ea 0x1fe22384df07ce) (w 0x1bbc24885210ce1 0xa470b4081830e 0xb5c26f8012810b 0x23e0ae8100810f)) (q (w 0xaa204ac2ad0015 0x12403f409d808e 0x130471280cc80ff 0x186434240a38016) (w 0x1bbc1ab85d7002a 0xbac03f401580b2 0x154a03fc00b0146 0x63417d84c50092)))))) (q (q (q (q (q (w 0x29600584470dde 0x6b4006835b07b5 0x1ac40908c76801b 0x2d424b40a9812a) (w 0x62c222802c815f 0x1314086402d8dde 0x2d6005818d05f6 0x2a05ec3290d65)) (q (w 0x338400c40398072 0x2c1e28d6e8033 0x7fc04589708183 0x30e1c1888e8117) (w 0x1ca019c03301d5 0x11fc05c83b100d6 0x9e40898be101e2 0x166c5ab8b8518ae))) (q (q (w 0x34c118406b8c5e 0xd0417d82cb019e 0x35ac03240738016 0x2e60a588ca80cb) (w 0x10ac20a83b100ea 0xec405c83e6818b 0x1bbc02484de8173 0x2bc1fc40c78016)) (q (w 0x2be01684090016 0x2bc21a80bb1721 0x223c4b88713005a 0x492057c00b06aa) (w 0x21b205dc00b0486 0xdb41a0848f07da 0x63409280bb02ea 0x223a05dc00b098a)))) (q (q (q (w 0x32626086ef146a 0xd0403680970771 0x222c06480010876 0x1c4c02584c11c4a) (w 0x9f4392406d8016 0x2c1a08be7156e 0x2ce23280b2812f 0x101c1a08295028d)) (q (w 0xd540598555086a 0x2c02c86ef031a 0x18e428e806480b3 0x10541294065911e) (w 0xcc402140b38c86 0x111c1f340438016 0x21c208833a8193 0x101c005801d00e2))) (q (q (w 0x336164800a80e3 0x2a068c2fb0015 0xcc400540dd85f2 0x38e19c800a81bf) (w 0x2a065c0950195 0x2540dc40e78596 0x3ae04a832e81d3 0x2a077c09505d1)) (q (w 0xbac00540d381a6 0x3d6396800a81e7 0x2a07bc3410015 0x164c005409b8136) (w 0x8e04a802281f7 0x2a04ac0cf0015 0x35400540cf837e 0x126024800a81ab))))) (q (q (q (q (w 0x1b12005c10f0015 0x2d2403c40fd8a22 0x3d414b81490316 0x1a6041806880f3) (w 0x7600e866b00e1 0x1e637780df00f1 0x20e1cd805f025d 0x21c20380b30291)) (q (w 0x166c03d4087869e 0x1c4071801c80f7 0x223c31980c4803b 0x29046ad805680e3) (w 0x21244208b4d1032 0x1c41808503108e 0x15e0298271060e 0xc1465480e503e5))) (q (q (w 0xe1c549407180a6 0x211c5a6874f07aa 0x9ac12587b700e2 0x2645ed88db0d8a) (w 0x14c182855b1c5e 0xd9c0cf826a8167 0x29ac3fb80710d96 0x214c42c8b4d0e9e)) (q (w 0x26471780b310aa 0x31602983050ab6 0x38e0298c4b00e1 0xf4c01c80c504e9) (w 0x1b2c0654039860e 0x21643ee87f7095e 0xaa43998bdb10aa 0x127c1948207047a)))) (q (q (q (w 0x55409d80990be2 0xd74030821f011a 0x14c182855b056a 0x38c31486b680c3) (w 0x29ac5ad8581093a 0x21544298b4d0e9e 0xe418481d50166 0xbc40b7806107a6)) (q (w 0x156c09887db00ae 0xc0201cc30704e2 0x15e021827110de 0x214c53580430a05) (w 0x14c098803900ae 0x1bbc5a4807e8073 0x294c057402d805a 0x156c05182b506ba))) (q (q (w 0x318422e842080af 0x204c3e08b511422 0xed43fd8803144a 0xd7455788c102c6) (w 0x156c0518447056a 0x14c18282750a66 0xdc400480570612 0x196c02c802d0602)) (q (w 0x1f6c01c82710262 0x125c20b8136805b 0x2ec22380c9018e 0xe437780dd0092) (w 0x10d404b4049805a 0x111c37780111c2a 0x100c4058e0280af 0xbd404d87c9080e))))))) (q (q (q (q (q (q (w 0x22ec5a385c10396 0x127c3fd8a251026 0x23cc45683b7076a 0xd740268aaf01aa) (w 0x2ec2238057056a 0xbc401c82710ab6 0xc0406e802d02de 0x4c4024800906e2)) (q (w 0x101a024c053060a 0x1bbc248801b1c42 0xad41ae820a80af 0x28045ad860d00ae) (w 0x29413a85850f26 0xad202bc6ef0ab6 0x1ff413a88c100aa 0x281440482dd05c6))) (q (q (w 0xc041b880091842 0xc2413881d500ae 0xb4178816f0092 0xb601c81310fb6) (w 0xfec04d84070191 0x204c45d85c10396 0x13445687fb144a 0x9c42ad82d506ba)) (q (w 0x1bbc00f814900a6 0x241b8830101be 0x108c364401f803a 0x6b41cf80070f9e) (w 0x215c68188ad0b82 0x28043fe88151912 0x7c1848c211012 0xdc4004834d05e2)))) (q (q (q (w 0xe4016801d0602 0xc14138855b0262 0x1dc04e400780a6 0x216453587f71952) (w 0x17c42f786c510a6 0x2ab200ec053060a 0x1ac200fc0530a0e 0x216453587f7040a)) (q (w 0x17c400e86c510a6 0x141c314862b003e 0x7618280530fb6 0x223a00fc14f1679) (w 0xc3408b402d8de6 0x7409f81c90e9e 0xc1c283855b04ea 0xb4029849b0fb6))) (q (q (w 0x126c081801f056a 0x4c428382710cb6 0x2a200ec007060e 0x21043568c4b0be2) (w 0x7418585fb0fb2 0xc140038131060e 0xa8c015401d80a6 0xa5c00a835706aa)) (q (w 0x11c4fe401580a6 0x47400882a9056a 0x1834314862b0236 0x1fa43ed84cd1086) (w 0x126c2ad816f0e9e 0xad2016c053060a 0x10fc04b403982aa 0xe400882691c2a))))) (q (q (q (q (w 0x540b7802d0a0a 0x9c424d86ef0262 0x32008c007003a 0x1f7c2f7800d8f7e) (w 0x2edc0ce8af90556 0xad41ae82750072 0x196c079806d0e26 0xc2424d85330ab6)) (q (w 0x56029830504e2 0x36c02a804f0169 0xb741718d3f04ea 0x7543d686670f1e) (w 0x156c00a82f102de 0x126c3ed801d04e2 0x460088309000e 0x52424d82d50055))) (q (q (w 0x56138807906e2 0x62c037843b1115 0x4c2ab80010786 0x1bbc1a780290036) (w 0x626080810922 0x4a00dc0f300d9 0xbc1e1877504ba 0x170c1ca839f07e2)) (q (w 0x1ff440a81fd115a 0x30845328809054a 0xdc4004801b05e2 0x130402580010602) (w 0x156c2488081010a 0x126c13883090616 0x522000c053060a 0x260148df50912)))) (q (q (q (w 0x17bc153800d0fbd 0xac01c8bb7033a 0xd34178800904ea 0xc24299855b0cb6) (w 0xd7415a849b04e2 0x4c40008053060a 0x1c00e8011002a 0x29ac5a1837c8003)) (q (w 0x34fc01d878f051e 0x63405a80db01da 0x1e02986ef01a2 0x62000c0a70001) (w 0x60a006c0011af2 0x355c18080c30bae 0x14c000800d06ba 0x16645e686c2801b))) (q (q (w 0x140c4208a41078e 0x2dc098800119c2 0x3bc18a401180a6 0x31641ec849f0f2e) (w 0x1fdc3618d3d17b6 0x212c0b787911482 0xe0403d88471082 0xf403586ad0602)) (q (w 0xbc4098800103f2 0xc1c00880b7001a 0x3464073401580a6 0x2d242fc80f701a6) (w 0x9cc2ea85cf0822 0x431780d1001a 0x69c20880728033 0x34c06680951196)))))) (q (q (q (q (q (w 0x1ca00dc0010c5e 0x232c2e78411013e 0x76000862f1692 0x2c0c484b3020d) (w 0x165462f801b003a 0x355c180862f0032 0xd740008015009e 0x14c06880f90022)) (q (w 0xe040d48c8c8017 0xf4035821b0d5a 0x42cd80dd052e 0x44005804d06ba) (w 0x6b4162401580a6 0x2b3c071849d093e 0x1fec3ec884119c6 0x1f6c0b7803f18f6))) (q (q (w 0xb8c6ab83010086 0xbc409880150612 0xad41ae80b7001a 0x4400582b104ea) (w 0x2bd2005c053060a 0x123c20380f7052a 0x6342628df50aa6 0x4622386ef01a2)) (q (w 0x101c47f81870cd9 0x35407d86890d0e 0x1bbc2cd80dd052e 0x22c008804d088e) (w 0x9945fd40158002 0x1d0c18b808f00ce 0x1f0c3ce8a4113b2 0xecc2b487bb0f72)))) (q (q (q (w 0xb8c0888b01097e 0x1f6c0b782750082 0x6605b813105e2 0x4c2a480f1001d) (w 0x17e400b80cf1b6a 0x6424b8407052a 0x105420b841101ee 0x14cc31780870172)) (q (w 0x4404582b5088e 0x3e00a83090002 0x23c1ed81ab0fa1 0x200c52087410f82) (w 0xe044608e2f0ff6 0x196c007830106e2 0xd7429980b70262 0x10400682f105c6))) (q (q (w 0x4413a80150612 0x2c000808b056a 0xe142b4400b80a6 0x1d4c1df840502fe) (w 0x207c36384db0a76 0x1efc3f980470f8a 0x2b41b78a410eba 0x1f643ef8a490fba)) (q (w 0x110c3ed8b3d0a0e 0x1944478069060e 0x2c24d857b0cb6 0x17bc2f885df0bae) (w 0xc241ac81310c5e 0x3041ae82b5138a 0x14c182800106e2 0x3041ae819c801b))))) (q (q (q (q (w 0x211c3ee800b0002 0x36029800d0d5a 0x3e3568a991679 0xc1c00f8ce10569) (w 0x29c098800b0002 0x8dc23e401186e2 0x1c07681cb06ca 0x13c00682f1016a)) (q (w 0x1a43ed86ef004a 0x4401b862f0bae 0x1e02983710002 0x21cc361826300e1) (w 0x214c42384d3041a 0x1f742b6876b0f1e 0x1040ce882f19c6 0x5bc003827505c6))) (q (q (w 0x2c24d80690fb6 0x29c09885ef05e2 0xdc184835d001a 0x443778025056a) (w 0x41b8862f0bae 0x2f6c028400780a6 0x189c3128a410802 0x210415382a514ba)) (q (w 0x2c1445f850714de 0x29c18083810262 0x2c24d800119c2 0xc1c003800d05e2) (w 0x3c15a401180a6 0x14c003800b0022 0x35447f8686801f 0x49407a804d030e)))) (q (q (q (w 0x42cd80dd052e 0x3b41b640118dde 0x2bd405a8009051e 0x22c008804f01a2) (w 0x1e9407540098002 0xef40e587b317f6 0x5041d980d70b2a 0x9d417180410ad2)) (q (w 0x126c2bd81310012 0x1d744ec800d05e2 0x1f8c3a187bf0fb2 0x157c18d85790366) (w 0xc7c00883090ae2 0xad43ee88470d66 0x6743ef89fb000e 0x4007808b06ba))) (q (q (w 0x3c01880530016 0x1e16380018002 0xd64004c00100b9 0x146401383068017) (w 0x14c00382f1016e 0x9c40058009060a 0xe9c05e8022801b 0x23cc5a388410442)) (q (w 0x20241c681091652 0x1f6c0b780d90936 0x2dc1ac82f106a6 0x183c2b188a50012) (w 0x7e4138800d0602 0x3e003800100a6 0x33a40d684a30125 0x20543ed8d03017a)))))))) (q (q (q (q (w 0x20241a987fd14d6 0x2dc00582f116b6 0x183c2b188a50012 0xc24138800d0602) (w 0x40298007001e 0x14c08c80068013 0x1c2f280528017 0x246c08032801b)) (q (w 0x462d782b4801f 0x3e0038053001e 0x46003801100a5 0x14c009ca070ee1) (w 0x272415a4015800e 0x17ec0918306802f 0x2400686ad1082 0x66098800f00a6))) (q (q (w 0x284074805b0005 0x12b42b087610f5e 0xd74638800b0042 0x310407e8019056a) (w 0x1f744148a410eba 0x211c42488410ffe 0x16d4007849b0d5a 0x14c098800d03f2)) (q (w 0x2c2a001c007060a 0x5c00480030c82 0x1c00180b70936 0x10ac03a400380a6) (w 0x4061888f00be 0x132413a400f8012 0x1b145988bc505c6 0x1e44520800f05e2)))) (q (q (q (w 0xf1c35688471082 0x17940018309000a 0x4c400380530012 0xe2418340058fb6) (w 0x210452080150d8a 0x4c42f280050d5a 0x4400380530012 0x21c1a78082800b)) (q (w 0x160048001000a 0x1c02980130261 0x4c41c48ab0801f 0x24002800f060e) (w 0x12007c00700a6 0x1c00782b505ee 0x244055400580a6 0x291c1ba8d8b01ce))) (q (w 0x10cc03789ef04ae 0x11413985cf00c6 0x194432083c717fe 0x24002800306b2) (w 0x1c0110002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,241),(1,1925306),(2,2081003),(3,112),(4,230),(5,1638498),(6,109),(23,1787965339641208836),(26,140203236532425),(40,2877989338365145890834),(41,124),(62,222656339492894),(68,131957099847791),(88,127242468005662085500534803),(91,2089050),(152,2080894),(183,12483739699),(246,127007083389081),(287,1823999633479925764),(290,37783101322572609460879364),(314,1245208),(346,1638472),(376,1490998),(384,1917034),(386,5),(387,1835104),(393,1823994135250616324),(448,1917027),(485,68623626614880074489707731238575890436),(641,25503285373),(1005,1523770),(1019,3514721),(1023,3449189),(1036,3481963),(1044,3481969),(1119,563009333626626098),(1129,195720653922377),(1291,1630365194897940522),(1398,69827377873004),(1455,1630365194897940554),(1489,563012083211141200),(1663,68727060840516),(1665,195721459228708),(1667,1585320401456848921),(1763,13577366650333441122352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xe00183530009 0x22457640058602 0x14c00680010262 0x3e05b80018006) (w 0xc1c13a85091a0d 0xaac01a81ed00a2 0x2400787db02de 0xd4c00040118002)) (q (w 0x1fdc30a86130022 0xe7c46982b51096 0xe0445f819719fe 0x140c42387ff1a06) (w 0x14001800d000e 0x912008c00f00a6 0xc14003800f0a12 0xc1a009c00500a6))) (q (q (w 0x1f6c1e58013006a 0x441c088410936 0x400483050a06 0x14c007800d000a) (w 0x2fc05840098006 0x8fc18980e1022a 0x1de43ba802f00fa 0xc2c1b1822705e2)) (q (w 0x924004819507fe 0x371c50b8b5f04be 0x1ffc41488191a06 0x211c4248427073e) (w 0x126c2818ba319fe 0xc1400780110702 0x1c00280030002 0xe04005800d00a6)))) (w 0x6 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  intro h32 h42 h44 h46 h50 h52 h58 h59 h61 h64 h95 h96 h107 h114 h122 h123 h125 h188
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u31 := (R u95 Z1534 95)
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
  have good : Claims4 f s2475457 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,Z965,Z1869,Z2794⟩,⟨⟨(R u71 Z302 71),Z3922,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1170,Z2038,Z2907⟩,⟨⟨(R Z552 u44 44),(R Z4009 u60 60),(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1418 96),(R Z2380 u106 106),Z3328⟩,⟨⟨(R Z763 u32 32),Z4108,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u1 Z1644 1),(R (R Z2618 u52 52) u59 59),Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3823,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1013,(R u6 Z1909 6),Z2817⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3944,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),(R u57 Z2081 57),(R u122 Z3092 122)⟩,⟨⟨(R Z601 u5 5),(R Z4029 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1486,(R u107 Z2415 107),Z3380⟩,⟨⟨(R u65 Z821 65),Z4145,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u42 Z1704 42),Z2683,Z3594⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,Z1057,Z1952,Z2843⟩,⟨⟨(R u42 Z431 42),Z3969,(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1292 u58 58),(R u107 Z2254 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4049,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1518 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3437⟩,⟨⟨Z882,Z4167,Z882,Z882⟩,Z1775,(R Z2721 u61 61),Z3658⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3898,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z486,Z3985,Z486,Z486⟩,Z1378,Z2304,(R u96 Z3303 96)⟩,⟨⟨(R u7 Z701 7),Z4073,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u95 Z1572 95),(R u57 (R u50 Z2497 50) 57),Z3489⟩,⟨Z925,Z1828,(R u50 Z2759 50),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z975 u52 52),Z1880,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z310 71),Z3928,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1189 u32 32),Z2045,Z2911⟩,⟨⟨Z576,Z4013,Z576,Z576⟩,Z1425,Z2386,Z3337⟩,⟨⟨(R u96 Z777 96),Z4112,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u1 Z1659 1),Z2630,Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3829,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1027 u5 5),(R u6 Z1921 6),Z2823⟩,⟨⟨(R u1 Z376 1),Z3948,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1234 57),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R Z3103 u123 123)⟩,⟨⟨Z613,Z4033,Z613,Z613⟩,Z1491,(R u107 Z2421 107),Z3386⟩,⟨⟨Z845,(R Z4155 u60 60),Z845,Z845⟩,Z1720,Z2693,Z3603⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,(R u6 Z1069 6),(R u7 Z1967 7),Z2847⟩,⟨⟨(R u42 Z440 42),(R Z3973 u60 60),(R u42 Z440 42),(R u42 Z440 42)⟩,(R u122 Z1315 122),(R u107 Z2258 107),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨(R u70 Z664 70),Z4057,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1523 96),Z2472,Z3445⟩,⟨(R Z897 u114 114),(R u107 Z1783 107),Z2729,Z3665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3903,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u107 Z504 107),Z3991,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1401 u32 32) u60 60),(R (R Z2325 u105 105) u125 125),Z3307⟩,⟨⟨(R u95 (R u71 Z720 71) 95),Z4078,(R u95 (R u71 Z720 71) 95),(R u95 (R u71 Z720 71) 95)⟩,(R u95 Z1578 95),(R u57 Z2506 57),Z3508⟩,⟨Z935,Z1837,(R u50 Z2766 50),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,Z1886,Z2808⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3932,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1200 96),Z2054,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z580,Z4017,Z580,Z580⟩,(R (R Z1451 u31 31) u61 61),Z2398,Z3352⟩,⟨⟨Z792,Z4136,Z792,Z792⟩,(R u65 Z1679 65),(R (R Z2644 u113 113) u123 123),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1037,(R u70 Z1940 70),Z2834⟩,⟨⟨Z391,Z3952,Z391,Z391⟩,Z1274,(R u107 Z2201 107),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z625,Z4040,Z625,Z625⟩,(R u96 Z1508 96),Z2432,Z3410⟩,⟨⟨Z856,(R Z4159 u60 60),Z856,Z856⟩,(R (R Z1745 u106 106) u114 114),(R Z2697 u114 114),Z3642⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3881,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),(R u7 Z1974 7),Z2854⟩,⟨⟨Z453,Z3977,Z453,Z453⟩,(R (R Z1344 u31 31) u59 59),Z2268,Z3292⟩,⟨⟨(R u70 Z676 70),Z4061,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R u95 Z1563 95) 96),Z2482,Z3469⟩,⟨Z903,Z1795,(R Z2750 u125 125),Z3689⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3907,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),Z2019,Z2890⟩,⟨⟨(R u107 Z513 107),Z3999,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u96 Z1408 96),Z2357,Z3317⟩,⟨⟨(R u95 (R u71 Z729 71) 95),Z4085,(R u95 (R u71 Z729 71) 95),(R u95 (R u71 Z729 71) 95)⟩,(R u96 (R u95 Z1616 95) 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3515⟩,⟨Z945,Z1847,(R u50 Z2771 50),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,(R Z1900 u69 69),Z2812⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3936,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,Z2062,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨Z587,Z4024,Z587,Z587⟩,Z1462,Z2411,Z3373⟩,⟨⟨(R u1 Z804 1),Z4141,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u50 Z1696 50),Z2679,Z3586⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1045,(R u70 Z1947 70),Z2838⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3963,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1281,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u122 Z3201 122)⟩,⟨⟨(R u6 Z635 6),(R Z4045 u60 60),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1512,(R (R Z2457 u44 44) u46 46),Z3425⟩,⟨⟨Z866,Z4163,Z866,Z866⟩,Z1758,Z2703,Z3652⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3885,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u71 Z1991 71),Z2858⟩,⟨⟨(R Z473 u106 106),Z3981,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u95 Z1365 95),Z2289,(R u96 Z3297 96)⟩,⟨⟨Z686,Z4068,Z686,Z686⟩,(R u96 (R u95 Z1567 95) 96),Z2487,Z3481⟩,⟨Z913,(R Z1822 u52 52),(R u50 Z2754 50),Z3707⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3911,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u95 (R u71 Z1153 71) 95),Z2028,Z2897⟩,⟨⟨Z527,Z4005,Z527,Z527⟩,(R u96 Z1412 96),Z2365,Z3321⟩,⟨⟨Z743,Z4089,Z743,Z743⟩,(R u96 Z1624 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3524⟩,⟨Z951,Z1851,Z2783,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,Z972,(R Z1874 u5 5),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z303 71),Z3923,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1176,Z2039,Z2908⟩,⟨⟨(R Z553 u44 44),(R Z4010 u60 60),(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1419 96),(R Z2381 u106 106),Z3331⟩,⟨⟨Z769,Z4109,Z769,Z769⟩,(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59),Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3826,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1019,(R u6 Z1912 6),Z2818⟩,⟨⟨Z368,Z3945,Z368,Z368⟩,(R u57 Z1229 57),(R u57 Z2083 57),(R u122 Z3093 122)⟩,⟨⟨(R Z602 u5 5),Z4030,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1487,Z2416,Z3382⟩,⟨⟨(R u65 Z824 65),Z4146,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u50 Z1705 50),Z2690,Z3596⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,(R u6 Z1060 6),Z1958,Z2844⟩,⟨⟨Z433,Z3970,Z433,Z433⟩,(R Z1293 u58 58),(R u107 Z2255 107),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4051,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1519 96),Z2463,Z3439⟩,⟨(R Z894 u114 114),(R u107 Z1777 107),(R Z2722 u61 61),Z3660⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),(R u71 Z2000 71),(R Z2882 u52 52)⟩,⟨⟨(R Z496 u43 43),Z3986,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1383,Z2306,Z3304⟩,⟨⟨(R u7 Z704 7),(R Z4074 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u95 Z1573 95),(R u57 Z2499 57),Z3491⟩,⟨Z928,Z1830,(R u50 Z2760 50),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z976 u52 52),Z1881,(R Z2805 u114 114)⟩,⟨⟨(R u71 Z311 71),Z3929,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1193,Z2048,(R u57 Z2926 57)⟩,⟨⟨Z577,Z4014,Z577,Z577⟩,Z1428,Z2390,Z3339⟩,⟨⟨(R u96 Z781 96),Z4132,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1661,Z2639,Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1028 u5 5),(R u6 Z1924 6),Z2824⟩,⟨⟨(R u1 Z377 1),Z3949,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1235 57),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3158⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,Z1499,Z2422,Z3388⟩,⟨⟨Z847,Z4156,Z847,Z847⟩,(R Z1742 u114 114),(R Z2694 u114 114),Z3613⟩⟩,⟨⟨⟨Z188,Z3878,Z188,Z188⟩,(R u6 Z1074 6),(R u7 Z1968 7),Z2849⟩,⟨⟨Z442,(R Z3974 u60 60),Z442,Z442⟩,(R Z1316 u89 89),(R u107 Z2259 107),(R u95 Z3257 95)⟩,⟨⟨(R u70 Z668 70),Z4058,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1532,Z2474,Z3446⟩,⟨Z898,Z1784,Z2736,Z3666⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3904,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),Z2005,Z2886⟩,⟨⟨Z506,Z3992,Z506,Z506⟩,(R u96 Z1402 96),(R Z2326 u125 125),(R u96 Z3308 96)⟩,⟨⟨(R u71 Z723 71),Z4081,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u95 Z1579 95),(R u50 Z2547 50),Z3509⟩,⟨Z937,Z1839,Z2767,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,Z999,Z1889,Z2809⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3933 u60 60),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,Z2059,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z583,Z4018,Z583,Z583⟩,(R (R Z1452 u31 31) u61 61),(R Z2404 u43 43),Z3353⟩,⟨⟨(R u1 Z795 1),(R Z4137 u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1687 u105 105) u113 113),(R Z2645 u123 123),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1039,(R u70 Z1941 70),Z2835⟩,⟨⟨(R u65 Z396 65),Z3955,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1275,(R u107 Z2205 107),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4042,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1509 96),Z2435,Z3415⟩,⟨⟨(R u50 Z858 50),Z4160,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1746,(R Z2699 u114 114),Z3644⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3882,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R u7 Z1976 7),Z2855⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,(R (R Z1345 u31 31) u59 59),Z2269,(R u96 Z3294 96)⟩,⟨⟨(R u70 Z677 70),Z4062,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u95 Z1564 95) 96),Z2484,Z3470⟩,⟨Z905,Z1799,(R (R Z2751 u113 113) u125 125),Z3690⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3908,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),Z2022,Z2891⟩,⟨⟨(R u107 Z516 107),Z4000,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1409,Z2358,Z3318⟩,⟨⟨(R u71 Z730 71),Z4086,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 (R u95 Z1618 95) 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3519⟩,⟨Z947,Z1848,Z2777,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3809,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1003,(R Z1901 u69 69),Z2813⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3937,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),(R u57 (R u42 Z2070 42) 57),(R u122 Z3089 122)⟩,⟨⟨Z590,Z4026,Z590,Z590⟩,(R u95 Z1468 95),Z2412,Z3375⟩,⟨⟨(R u1 Z806 1),Z4142,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u42 Z1698 42),Z2680,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1048,(R u70 Z1949 70),Z2839⟩,⟨⟨Z421,Z3964,Z421,Z421⟩,Z1283,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u122 Z3202 122)⟩,⟨⟨(R u6 Z638 6),Z4046,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3432⟩,⟨⟨Z872,Z4164,Z872,Z872⟩,(R Z1768 u43 43),Z2704,Z3653⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3886,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u71 Z1993 71),Z2859⟩,⟨⟨Z474,Z3982,Z474,Z474⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2297 u46 46) u61 61),(R u96 Z3299 96)⟩,⟨⟨(R u7 Z691 7),Z4069,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 (R u95 Z1569 95) 96),(R u57 (R u50 Z2490 50) 57),Z3483⟩,⟨Z916,(R (R Z1823 u44 44) u52 52),Z2755,Z3708⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3912,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),Z2033,Z2898⟩,⟨⟨Z528,Z4006,Z528,Z528⟩,(R u96 Z1413 96),Z2369,Z3323⟩,⟨⟨Z746,Z4104,Z746,Z746⟩,(R u96 Z1627 96),Z2594,Z3545⟩,⟨Z952,Z1852,Z2787,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z973 u52 52),(R Z1875 u5 5),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z308 71),Z3924,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1184 u32 32),Z2042,Z2909⟩,⟨⟨Z560,Z4011,Z560,Z560⟩,(R u96 Z1420 96),Z2382,Z3333⟩,⟨⟨(R u96 Z771 96),(R Z4110 u60 60),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u1 Z1653 1),Z2626,Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3827,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1022,(R u6 Z1915 6),Z2820⟩,⟨⟨(R u1 Z370 1),Z3946,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),(R u42 Z2126 42),(R u122 Z3094 122)⟩,⟨⟨Z609,Z4031,Z609,Z609⟩,Z1488,(R u107 Z2419 107),Z3384⟩,⟨⟨(R u65 Z830 65),Z4153,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u50 (R u42 Z1707 42) 50),Z2691,Z3599⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,(R u6 Z1063 6),(R u7 Z1962 7),Z2845⟩,⟨⟨(R u42 Z434 42),Z3971,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1294 u58 58),(R u107 Z2256 107),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4054,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u96 Z1520 96),Z2470,Z3441⟩,⟨(R Z895 u114 114),Z1778,(R Z2725 u61 61),Z3661⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3901,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1122 7),(R u71 Z2002 71),(R Z2883 u64 64)⟩,⟨⟨(R Z500 u43 43),Z3987,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1389,Z2317,(R u96 Z3305 96)⟩,⟨⟨(R u71 Z714 71),Z4075,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u95 Z1575 95),(R u57 Z2503 57),Z3498⟩,⟨Z931,Z1831,(R u50 Z2764 50),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z977 u52 52),Z1883,Z2806⟩,⟨⟨(R u71 Z312 71),Z3930,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1194 96),Z2049,(R u57 Z2927 57)⟩,⟨⟨Z578,Z4015,Z578,Z578⟩,Z1434,Z2392,Z3341⟩,⟨⟨(R u96 Z784 96),Z4134,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u65 Z1670 65),(R (R Z2641 u113 113) u123 123),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3833,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,(R u70 Z1935 70),Z2829⟩,⟨⟨(R u1 Z379 1),Z3950,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R (R (R u42 Z2142 42) u46 46) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,Z1500,(R u107 Z2425 107),Z3390⟩,⟨⟨(R u50 Z849 50),Z4157,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R Z1743 u106 106) u114 114),(R Z2695 u114 114),Z3620⟩⟩,⟨⟨⟨Z189,Z3879,Z189,Z189⟩,(R u6 Z1077 6),(R u7 Z1971 7),Z2850⟩,⟨⟨Z448,Z3975,Z448,Z448⟩,Z1322,Z2266,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4059,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 (R u95 Z1561 95) 96),Z2476,Z3456⟩,⟨Z900,(R u107 Z1786 107),(R (R Z2747 u113 113) u125 125),Z3668⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3905,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),Z2011,Z2887⟩,⟨⟨(R u107 Z507 107),Z3997,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u96 Z1406 96),(R (R Z2327 u105 105) u125 125),(R u96 Z3309 96)⟩,⟨⟨(R u95 (R u71 Z726 71) 95),Z4082,(R u95 (R u71 Z726 71) 95),(R u95 (R u71 Z726 71) 95)⟩,(R u95 Z1586 95),(R u50 Z2548 50),Z3510⟩,⟨Z939,Z1841,Z2768,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,Z1892,Z2810⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3934 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1204 96),Z2060,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z584,Z4020,Z584,Z584⟩,(R Z1453 u61 61),(R u107 Z2409 107),Z3357⟩,⟨⟨(R u1 Z798 1),Z4138,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1693,(R (R Z2646 u113 113) u123 123),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R u70 Z1944 70),Z2836⟩,⟨⟨(R u65 Z399 65),Z3956,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1277,(R u107 Z2214 107),(R u122 Z3195 122)⟩,⟨⟨(R Z628 u69 69),Z4043,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1510 96),Z2444,Z3417⟩,⟨⟨(R u50 Z860 50),Z4161,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1749,Z2700,Z3645⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3883,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1100 70),(R u7 Z1978 7),Z2856⟩,⟨⟨(R Z469 u106 106),Z3979,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1346 u59 59),(R Z2275 u106 106),Z3295⟩,⟨⟨(R u70 Z679 70),Z4063,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 (R u95 Z1565 95) 96),Z2485,Z3472⟩,⟨Z907,Z1800,(R (R Z2752 u113 113) u125 125),Z3691⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3909,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u95 (R u71 Z1150 71) 95),Z2023,Z2892⟩,⟨⟨(R u107 Z519 107),Z4003,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1410,Z2359,Z3319⟩,⟨⟨(R u95 (R u71 Z732 71) 95),(R Z4087 u60 60),(R u95 (R u71 Z732 71) 95),(R u95 (R u71 Z732 71) 95)⟩,(R u96 (R u95 Z1620 95) 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3521⟩,⟨Z949,Z1849,Z2781,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,Z1004,(R Z1902 u69 69),Z2814⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3938,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),(R u57 (R u42 Z2072 42) 57),(R u122 Z3090 122)⟩,⟨⟨Z596,Z4027,Z596,Z596⟩,(R (R Z1479 u89 89) u125 125),(R u107 Z2413 107),Z3376⟩,⟨⟨(R u1 Z811 1),Z4143,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u50 Z1699 50),Z2681,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1051 u69 69),(R u70 Z1950 70),Z2840⟩,⟨⟨(R u42 Z425 42),Z3967,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1286,(R (R u107 Z2221 107) u123 123),(R Z3208 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4047,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1516,(R (R Z2459 u46 46) u64 64),Z3433⟩,⟨⟨Z873,(R Z4165 u60 60),Z873,Z873⟩,(R Z1772 u43 43),Z2706,Z3654⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3896,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u71 Z1994 71),Z2863⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,Z1375,(R (R Z2299 u46 46) u61 61),(R u96 Z3300 96)⟩,⟨⟨(R u7 Z695 7),Z4071,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 (R u95 Z1570 95) 96),(R u57 (R u50 Z2493 50) 57),Z3486⟩,⟨Z921,(R (R Z1824 u44 44) u52 52),Z2757,Z3710⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3915,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u95 (R u71 Z1156 71) 95),Z2034,Z2903⟩,⟨⟨(R Z550 u44 44),Z4007,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1414 96),Z2371,Z3325⟩,⟨⟨Z752,Z4105,Z752,Z752⟩,(R u96 Z1639 96),(R (R Z2615 u52 52) u59 59),Z3546⟩,⟨Z953,Z1860,Z2788,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z974 u52 52),(R Z1876 u5 5),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z309 71),Z3927,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1187 u32 32),Z2043,Z2910⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,Z1421,Z2385,Z3335⟩,⟨⟨(R u96 Z775 96),Z4111,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u1 Z1655 1),Z2627,Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3828,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1025 u5 5),(R u6 Z1918 6),Z2821⟩,⟨⟨(R u1 Z373 1),Z3947,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1232 57),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3095⟩,⟨⟨Z610,Z4032,Z610,Z610⟩,Z1490,(R u107 Z2420 107),Z3385⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4154,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u50 (R u42 Z1710 42) 50),Z2692,Z3602⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,(R u6 Z1065 6),(R u7 Z1965 7),Z2846⟩,⟨⟨(R u42 Z437 42),Z3972,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1295 u58 58),(R u107 Z2257 107),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4055,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1522 96),Z2471,Z3443⟩,⟨(R Z896 u114 114),(R u107 Z1780 107),(R Z2726 u61 61),Z3663⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3902,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1126 7),(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z501,Z3988,Z501,Z501⟩,(R (R Z1400 u32 32) u60 60),(R (R Z2323 u105 105) u125 125),(R u96 Z3306 96)⟩,⟨⟨(R u71 Z717 71),Z4076,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u95 Z1576 95),(R u57 Z2505 57),Z3500⟩,⟨Z933,Z1833,(R u50 Z2765 50),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z1884,Z2807⟩,⟨⟨(R u71 Z313 71),Z3931,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1198 96),Z2051,(R u57 Z2928 57)⟩,⟨⟨Z579,Z4016,Z579,Z579⟩,(R (R Z1450 u31 31) u61 61),Z2396,Z3351⟩,⟨⟨Z787,Z4135,Z787,Z787⟩,(R u65 Z1673 65),(R (R Z2642 u113 113) u123 123),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,(R u70 Z1938 70),Z2833⟩,⟨⟨(R u1 Z385 1),Z3951,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1272,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,(R Z1502 u32 32),(R u107 Z2427 107),Z3405⟩,⟨⟨(R u50 Z854 50),Z4158,(R u50 Z854 50),(R u50 Z854 50)⟩,(R (R Z1744 u106 106) u114 114),(R Z2696 u114 114),Z3623⟩⟩,⟨⟨⟨Z190,Z3880,Z190,Z190⟩,(R u70 Z1086 70),(R u7 Z1973 7),Z2853⟩,⟨⟨Z450,Z3976,Z450,Z450⟩,Z1330,Z2267,Z3291⟩,⟨⟨(R u70 Z674 70),(R Z4060 u60 60),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 (R u95 Z1562 95) 96),Z2479,Z3458⟩,⟨Z902,(R u107 Z1789 107),(R (R Z2748 u113 113) u125 125),Z3670⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u95 (R u71 Z1144 71) 95),Z2016,Z2888⟩,⟨⟨(R u107 Z510 107),Z3998,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u96 Z1407 96),(R (R Z2328 u105 105) u125 125),(R u96 Z3310 96)⟩,⟨⟨(R u71 Z727 71),Z4084,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 (R u95 Z1614 95) 96),(R u50 Z2560 50),Z3512⟩,⟨Z942,Z1842,(R u50 Z2770 50),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,Z1895,Z2811⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3935,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1207 96),Z2061,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z586,Z4023,Z586,Z586⟩,(R (R Z1454 u31 31) u61 61),Z2410,Z3372⟩,⟨⟨(R u1 Z800 1),Z4139,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u42 Z1695 42),Z2678,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1043,(R u70 Z1946 70),Z2837⟩,⟨⟨(R u65 Z405 65),Z3962,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1280,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3198⟩,⟨⟨Z633,Z4044,Z633,Z633⟩,(R u96 Z1511 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3424⟩,⟨⟨(R u50 Z863 50),(R Z4162 u60 60),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1752,Z2701,Z3651⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3884,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u71 Z1988 71),Z2857⟩,⟨⟨(R Z472 u106 106),Z3980,(R Z472 u106 106),(R Z472 u106 106)⟩,(R (R Z1348 u31 31) u59 59),Z2276,Z3296⟩,⟨⟨Z682,Z4065,Z682,Z682⟩,(R u96 (R u95 Z1566 95) 96),Z2486,Z3477⟩,⟨Z911,(R (R Z1820 u44 44) u52 52),Z2753,Z3696⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3910,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),Z2025,Z2896⟩,⟨⟨Z521,Z4004,Z521,Z521⟩,Z1411,Z2363,Z3320⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,(R u96 (R u95 Z1623 95) 96),(R (R u50 Z2566 50) u58 58),Z3522⟩,⟨Z950,Z1850,Z2782,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3818,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1009,Z1905,Z2815⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3943,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),(R u57 (R u42 Z2074 42) 57),(R u122 Z3091 122)⟩,⟨⟨Z599,Z4028,Z599,Z599⟩,Z1481,(R u107 Z2414 107),Z3378⟩,⟨⟨Z814,(R Z4144 u60 60),Z814,Z814⟩,(R u50 (R u42 Z1701 42) 50),Z2682,Z3593⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,(R Z1053 u69 69),(R u70 Z1951 70),Z2841⟩,⟨⟨(R u42 Z428 42),Z3968,(R u42 Z428 42),(R u42 Z428 42)⟩,(R Z1291 u58 58),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3211⟩,⟨⟨(R u6 Z644 6),Z4048,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,(R (R Z2460 u44 44) u64 64),Z3434⟩,⟨⟨Z876,(R Z4166 u60 60),Z876,Z876⟩,(R u107 Z1774 107),Z2713,Z3656⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3897,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z480,Z3984,Z480,Z480⟩,Z1377,(R (R Z2301 u46 46) u61 61),Z3301⟩,⟨⟨(R u7 Z697 7),Z4072,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u95 Z1571 95),(R u57 (R u50 Z2496 50) 57),Z3488⟩,⟨Z924,(R (R Z1825 u44 44) u52 52),(R u50 Z2758 50),Z3712⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3916,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z2035,Z2906⟩,⟨⟨(R Z551 u44 44),Z4008,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1416,(R Z2377 u106 106),Z3327⟩,⟨⟨(R Z760 u32 32),Z4107,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1640,(R (R Z2616 u52 52) u59 59),Z3550⟩,⟨Z956,Z1866,Z2793,Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
