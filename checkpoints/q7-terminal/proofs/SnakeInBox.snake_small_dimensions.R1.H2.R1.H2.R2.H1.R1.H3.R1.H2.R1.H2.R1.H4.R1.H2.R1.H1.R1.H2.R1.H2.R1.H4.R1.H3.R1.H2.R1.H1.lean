import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012447
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 34 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 34) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 34 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 34, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 34, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 34 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012447
namespace Q7.Orbit012447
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
    (ports : Ports p a b c d e len = [0, 34, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012447
namespace Cert012447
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
end Cert012447
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert012447
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 7147429601283) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 79791760605869319544422404)) (.fork (leaf 92919001325701) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 81000834017453136196747268))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 7527046280383705464964)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801187861))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 117108257235091))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (.fork (leaf 87421443301523) (leaf 118207768879251)) (.fork (leaf 118208171548823) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 48929945346069)))) (.fork (.fork (.fork (leaf 31338296188951) (leaf 31337759301641)) (.fork (leaf 48932092846103) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 120407194820755) (leaf 8043618172539877081226))) (.fork (.fork (leaf 1286173) (leaf 86322065875085)) (.fork (leaf 121506572230797) (leaf 121508719730829))))) (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 52228882882575) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550765582) (leaf 105014032031887))) (.fork (.fork (leaf 105014031999119) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528744465) (leaf 88521357631641)))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528894275619)) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905424130211) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (.fork (leaf 125905692565637) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239724199971)))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (leaf 127004935774371))) (.fork (.fork (leaf 127005338443943) (leaf 8486322024707295297670)) (.fork (leaf 101716168335525) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 129204361732267))) (.fork (.fork (leaf 129204227498147) (leaf 6862972516324592599178)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 130304007577765)) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 131403384971407) (leaf 105015105872015)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 62125695688721) (.fork (leaf 97318524526761) (leaf 106114751783085)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 106114751733905)) (.fork (leaf 63225610018867) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225610002467))))) (.fork (.fork (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 31339638464533))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 66524279136281) (leaf 66524279119897)) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 1548349) (leaf 33539064504349))))) (.fork (.fork (.fork (.fork (leaf 68723570860085) (leaf 68723570860061)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 34638576148527)))) (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96114251527134608856825886) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551768223) (leaf 9371806279240076607646)) (.fork (leaf 1581121) (leaf 141300197744829)))) (.fork (.fork (.fork (leaf 141300197744825) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 141300197695665))) (.fork (.fork (leaf 141300197695649) (leaf 7121298999747529801888)) (.fork (leaf 55530505183301) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 125908377215173))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107132035271))))) (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 51132727140427) (.fork (leaf 59929625469003) (leaf 114912724082885)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 1695823)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62128917192721)) (.fork (leaf 8855446076609906966728) (leaf 1728595)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51133264076883) (leaf 48933972369429))) (.fork (.fork (leaf 51132995624981) (leaf 51133264076821)) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909905995))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 122610245066955) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 53332555767885) (leaf 68725987057749)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 105180088500219139439820828) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 53332690051161) (leaf 106390194929471084095537232)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 57731139018789))) (.fork (.fork (leaf 59930162274341) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132933) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))) (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 128108608659625))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))) (.fork (.fork (.fork (leaf 1925227) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411765419) (leaf 129207851638955))))) (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 110016824868412175078228012)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 132507057823917) (leaf 139104396091565)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 140203773485231))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129856913489) (leaf 62129722695729)))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (.fork (leaf 16443662547) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))))) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224719085)) (.fork (leaf 141304224719069) (leaf 141304224653533)))) (.fork (.fork (.fork (leaf 141304224653501) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358985919) (leaf 141304358953151)) (.fork (leaf 141304358887647) (leaf 141304358887615))) (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345))))) (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 141304359002305)) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 9482770506747171700960)))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3375377) (leaf 3408145))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3522833) (leaf 3391763))))) (.fork (.fork (.fork (.fork (leaf 3490067) (leaf 3178773)) (.fork (leaf 3277077) (leaf 3211543))) (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3490073)))) (.fork (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3522847)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178789) (leaf 3195173)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3244331) (leaf 3326251)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875))) (.fork (.fork (leaf 3326271) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3211591))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3457353) (leaf 3490121))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3277139) (leaf 3342675))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))) (.fork (.fork (.fork (.fork (leaf 3359063) (leaf 3490139)) (.fork (leaf 3277149) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457387) (leaf 3309933)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3424627) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1105931) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11678048302) (leaf 12214255623))))) (.fork (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 647179) (leaf 1695755))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 94568603549726) (leaf 95668115193886)))) (.fork (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 136350046027806) (leaf 138549069316126)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996)))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266795671606) (leaf 12214460470)))) (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 12482895930) (leaf 13893058618)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 136351925076026))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def trieR : Replay.Store := .fork trieRL trieRR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert012447
namespace Cert012447
open Q7.Orbit012447
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 34, 36, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert012447
namespace Q7.Orbit012447
open Cert012447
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
end Q7.Orbit012447
namespace Q7.Orbit012447
open Cert012447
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
end Q7.Orbit012447
namespace Q7.Orbit012447
open Cert012447
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 34 36 56 = [0, 1, 2, 4, 4, 7] := by decide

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
end Q7.Orbit012447
namespace Cert012447
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 35] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨linkRootsLLRRL m,linkRootsLLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 27, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨linkRootsLRRRL m,linkRootsLRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRR :=
  ⟨linkRootsLRRL m,linkRootsLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLR {f : Assignment} (m : Model f) : Replay.Claims f trieLR :=
  ⟨linkRootsLRL m,linkRootsLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsL {f : Assignment} (m : Model f) : Replay.Claims f trieL :=
  ⟨linkRootsLL m,linkRootsLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),(m.bitC 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨linkRootsRLRRL m,linkRootsRLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLL :=
  ⟨⟨⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.bitC 30 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 3 (by decide)),(m.bitC 35 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 40 3 (by decide)),(m.bitC 40 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 44 4 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨linkRootsRRRRL m,linkRootsRRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRR :=
  ⟨linkRootsRRRL m,linkRootsRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRR {f : Assignment} (m : Model f) : Replay.Claims f trieRR :=
  ⟨linkRootsRRL m,linkRootsRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsR {f : Assignment} (m : Model f) : Replay.Claims f trieR :=
  ⟨linkRootsRL m,linkRootsRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRoots {f : Assignment} (m : Model f) : Replay.Claims f trie :=
  ⟨linkRootsL m,linkRootsR m⟩
end Cert012447
namespace Q7.Orbit012447
open Cert012447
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 34, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012447
namespace Packed012447
open Replay
def s0 := Cert012447.trie
theorem start {f : Nat → Bool} (c : Cert012447.Roots f) : Good f s0 := init c
end Packed012447
namespace Packed012447
open Replay
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,9395605508,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,81369497767952,151742536912913,327691245096978,433244361363475,362876690927636,50583172648983,59379265671192,59379802542105,332092513292314,340888606314523,393665164447772,464033908625437,340889143185438,393665701318687,464034445496352,393666775060513,464035519238178,85771840229411,94567933251620,217713235562533,94568470122534,367281180872743,376077273894952,376077810765865,393669996810282,499224186818603,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,230921334984762,230917037920315,477242008440892,442056560644158,512428528144447,459649820430400,512430675628097,512426378563650,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,204530908565580,239718501879885,459650896138318,486040249208911,521224621297744,459650894303313,521223547293778,521227842523219,486039173369940,521223545458773,21745864791,25503961177,29798928475,21206896733,59867893857,64162861155,55570829413,408630210234900743977504870,208931102888039,195736424386664,208930563919977,490440443531370,477245765029995,490439906529388,208932176760941,204533591281774,208931639627887,208931637792880,490441517404273,486042931925106,490440980271219,481642737930356,34536448719079703908469,244119770468470,230925091967095,244119231500408,512434432610425,525628572143738,239722258862203,244120305373308,525630184984701,521231599505534,525629646016639,516831405510784,31947657345,33021399170,31410196611,31408623748,33021464709,31947067526,31946543239,31945494664,33020809353,33020285066,33019236491,26576785548,22281818253,3664450022650534889795930886286,66311590031,67385331856,65774129297,65773605010,66311000211,66310475924,66309427349,67384742038,67384217751,67383169176,60941766809,56645750938,302267762492004626020765851,274910391472284,266113224183965,266113223659678,266113222611103,274909317206176,274909316681889,274909315633314,257312835670179,257312834621604,257308539654309,556419732115622,547622564827303,547622564303016,556418657849513,556418657325226,538822176313515,279308438048940,266113761120429,266113760596142,266113759547567,279307900653744,279307900129457,279307899080882,261711418069171,261707123101876,547623101763765,547623101239478,560817241297079,560817240772792,279309511921849,274910928015546,274910927491259,274910926442684,279308974526653,279308974002366,279308972953791,270508584964288,270504289996993,556420268658882,556420268134595,560818315169988,560818314645701,30507002302834934255472677865918664,3723878398533908715133967536330,275657520292919820109484235,33945864616760112255182,33946116849130403926225,374793864665728548109258965,295012731564574974149791959,27451673835331179581658,3367337155829698736959615799515,311907879299243541086212317,23909610725211147210974,2416152800,6174249185,10469216482,36780085476,38390698214,40538181864,44833149162,3490025708,4026896622,7248122096,11543089394,37853958388,38390829302,41612054776,45907022074,120960507810043,129756600832252,116561923903741,116561923379454,129757137703167,120959970414848,120959969890561,129756063437058,129756062912771,31289353326164871090436,33650536567599693697285,394124871286943072905269510,33945864629959086248199,191337842970888,200133935993097,186939257491722,472847183614219,481643276636428,468448598135053,472846644646158,481642737668367,226526510551312,235322603573521,222127925072146,508035851194643,516831944216852,503637265715477,2337514919485463383937099796760,101210296602,2476167837747515523381427867931,110874169628,37635807919851809476894,116241502495,111947714848,111947911457,110876397859,20203726429766389912307142815322409,295012141304800008190693674,461828554846755158853521708,473913975381508598435877165,494455678061052546466844975,2297839181240535331792960917808,2416735834053376898483818205489,22068380863841420033864592079065394,295012731600610359648588084,2060145022143449308805405741365,2139382855178826834701491671350,2476177510334592010144664064311,113021456696,1911609144309427916660282003770,102822875451,1911609144309409902263651832125,1911609144309572047243131523390,1911606725867492890238977347903,1911606725867474862646328332608,3050464403865959057973161627969,2416744296976998214624686018883,2060145021258005580073207730500,696978715322273208257674721511243397075271,85080409585215455019622469322819801419,36750364204313750999373,85080409585223917500413821525277937998,278084965896596592349352272,102823137618,85080896402689045516132031130746425687,116242747739,102286266716,113023684957,102284235102,110874038623,101210362208,112486945121,301057360662582140735721828,30550979072081988686183,26123706470962144219497,1709784646780773366659653855012440492937579,113021522284,83493359981,3773388737842498116878146539886,83086161844304760700203810415336296816,478750269027835068952154481,484784271504135513069195635,3723878398533872666537954611572,102285480310,3819501137640591736,3070237586602510439716137668985,101211738491,113022505341,307095643360032216690594175,3783299521305122794240196153728,8600633083084024076584563507335557,20203548093857361500525246817014154,2060141394480546736185683612043,28485177916393698759052,105505984909,470277161668759962972721550,67797605706495997883648211980384342418,3070244840157428127491185906067,233350873089307347243700629,229719520423821929511358870,85080896402656397139494066357909393818,3723877189608053071708579172764,102823268765,461828407236833154376339871,3763492480381354750471275680162,10304702164991478401066422056653219,111948763556,94768894373,37192869928888724754855,301056475002715806500065705,3050424501049752422387882791340,102286004654,3773395998924588214412358717871,111950074288,4129922732009881355041239863729,102284038578,3773381483992414502928971338163,3783299521305122734857978089909,3723877189608053071707773866424,33507748967255159102491583862608315,25151445801896717317554086385226172,3525797111177821447951515521469,1911609144309572040648746340798,4169529558678970041954773569984,9817300338970708342938067867996611,114095002052,102820975046,3080149578991026791500423827911,696982703330798930958198791397331092312520,3723878399419406515654096589257,10385831768338971542009828030419403,270832000265732524266361293,1733320387077744279796490441167,297430878405763610013012432,3050428136091370625695795515857,10304078169458791172989369094705618,1822452069906183584195434549715,3763492480381408740881655828948,302266581756288516842918357,3733781915305984538622387294678,30992779768966474831232562157818328,555392668548685884668290331002590109766106,75729922594317519256485578309858745209281148339661022053994990,24501695552863879513411458949485040,101212262897,25151356598886822673028004585443826,3070237586602492414317411734004,3793203039553154298817187156469,251485055297462513474933240,3723878398533908730519077163514,28558900509164714133691707377095163,25151356598886822673028006196384252,2565115733447445761536896995839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5637224980390862933596994587892298655339642263028652020159564134889030265917904284651568536838535989151860363791138324663150812510567679658481778116533514797486165012383949384708198523925298641438200434356231805041452586445487667220403980545053263527510672759424381568488264167824246146597955197752179314737574202494502606034549761299792546384411966390606453041166517865711968732512323371975351363719125782062419500083288638164989925434531565775539872187383222235793591806577024603014997910780342375742060945333019272227485973944278887836797544262686100546892690745837084993203681096376210058317784670050827415122266432231366132036200241418485582039120660079712542539973291323893547521914111590660106256873405978276248894771050777489435291386881366520276424768300143807856819334484150815081395769029576044268620204109176404046335101136724513651780689167921288232995479764770791517400120924331296725046538752911003990279634313443676206948806551895196683412885911232262211704800633565890251844107783294846631977486534515964746584829333077593977737662292304945321530434290444947021085988486158183777172168657227856550146251591373038804644449975770104095480268488816929412850704799496283977692221951239440037066653373670838454392959064628822207017530437182820166346098746082347843577748105042363786811053745424471655159959390367284551915110243113231674567915138606184213038033109875969549412719026720265973990463270996410111647329783355219725610655558448691347524203741978866396699970964268789871825181472133758659438891951571948017023510594587963675612262888905754949380792123247075817333037751469134605313185090458795194623994240495577351529566727126995687552040879493366843892076215955114452585940478843564863060445081331893713029849016690261627219772213978215817814079992110134395968578160169956293104311524713497349718940695889481862782902270484292683632904788680303114158994587712333326952601613489418070652629297096957954008749180872176093004398793116087549699194443754613891416341679028535855148558926953815566550952513522393385468416179060135539586421820444147719171992553878428456013128962345817826343103290520284781264587863288323872956215644721897431348811259593648497652600962565660677879766345286143705721491986374708780629277761001839698686458702695914683894150022602686068267725479552570886674550620163193977361904056839477713531872030250623458451094134563215514006253434220487365118459240936498233246570488895166296668885903578351507541432393767444870586366963833593369949300767276613326654592235594980739029110026967266869696975891574758778485606601570855526847463073479153387356201088380312537939662273670790376080523246179162167912126416082481686807696442314521714819275710911586796593124984781813304343249414885357287313872362220486857877527866447332268557508789705946979459891351989724622894769297354667942498733863196357443919593524559803750884078820557814752988902119816816584560721995386370473123445524673384314606723923714262638794907842432012371582210969052861476997991136006039374317493991836779614653612210500381612539598900152131660563284163226822719685110877986454082531240487476973110815604658509841559267613959182675543426513365903818648335260432691967329908299127827588363634804253185046238484768821829208426948430969760407334496220123646482195123674910612700734707965879227314544105118369647428800479942328127827501414186976193772286560984428967735627485588071956855131027836107600739922804192840927836697240392819039506533952236662554886446041430405223102669756532128587279170377109526677965148643972403887747825823066666128964187376275022699383578008034449108312693513357750155970278766251229862119534437224046525676817839455753738981884982407917765226274070878509628640609426255666947995848182786713585656346149295281317573783347862204251683378674038205473894486610069155914902759574427597909865262859859552812984111635304532876473558282877351531159010277575372077380216692146755612690306651991597455619915793877296410171383039886327966001215673999006086146873098599098076864664953204408126416913134022573386306305187432815280404358821492809030696169271393055723864344717655939360908879628320011426654472878952936003676451848956730434055633132903536549589823906358051005737385636222914150953696011514614215121545896206008322)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [57159562523592106204728568221783953920,301058836456188620449812994,24989077542822864908519858592584195,70456386216624323759461067773664432647,372358007887384040822149641,115170382346,461828554846790351815905804,3367340786149004507199608328717,59818018515166774244110451217749119506,30992789678531565930422283925426707,3783298311641415349487571767828,30992789678531565930457468298039830,30506011840789780536677421177147928,479948568225676996370371098,3050483751550022149209778098715,70452816175774495827795735522111001120,479958604479581744309408307,70457359891139638563532955323616924214,268405146651481279625531959,115168023096,28558900489821458225924685060149817,30830520495764186410572067213316668,116242682431,85080734143412216007620653001469497921,3773381483992360453135567295055,30551285371840016159316,3733781919438559667073520112214,30506011840789780536677421982454362,28558900509164714169720504127623771,1911609144309572047243131654748,3109912123005168590539379774045,461828407164757958756635234,3783299521304960605267365433958,114097164903,3733780710070000138491606798952,253228318989209752806616308309103350383,233350430241601706659713648,1911609144309409902262846526065,195868859424670205243167346,3723877189608053071699988222579,101209379444,15659902110184014156994529186321013,1911609144309427916661356008054,261155133526676654000935545,2139417916241204956589598675578,3723878398533908688737902826117,268405146651490075718423174,116242879111,30551285345448515605130,2297893584083135731408305328786,3733780710070000138483015848611,29856974740725743914825768682164965,3070244839271966393151471260432,3763492480676610742045980365587,250275686990192692815467289,3525852721765523720893554037533,28558900509164714133691705498047265,3783299521305122776637540635428,102282859309,3783299521305122741453168022318,28558900509164714169729300220646225,115169989458,3773381488715303467134850044756,3773388737842498116878146016085,93911472059502939049410984021916470277214079161174,696981374102783336583550534367036677165911,5709671416650001142840271284790201343992959833,28558900509164714133691707108660058,30911600537987745288226335697998683,3733773447659456241663342318428,422939670572992182860577916884360791362070212309436372076770923516,30506011840789780536692826153063421,249905248999747463862172501622948336639]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2912094589423296181939544031053778469436233427868069874036594000136612475520151532424186418395484909706487336771236996011331214642910271084468798053042203358485419428023039859532202936600105274206252981313048614536506967172342979420632024227225237580287125154907722194625251452033310312269640328177632677347997377701595549343563762171743699792023530196116242225590921373451897400612063428806308704030153539244354232107495367275071618448380273208830052930466161228637715806788643789469381031695335555744268287095248306294584738057465961714850286264814577076759614623729257089042735443409205251181233457560360933467080707155247853084850864263821404855977704159177951027375378560434051452443096280003862821595707161453092409395641978498178919090343813937009359605034085783439654771232359934333397132128380221926453800535029685819110850904514108480152701110336768385735555760598264041845012201976929904788319792162155788202197087956185449749528754220690609138468500100148233687749661328812309760893305160828537338156535284182832024517556905706157081358045045381759132070954306949227132164468149345439661544809818392242265030473964514194555895008054895903426392782804722046153745707798985682623258478944828037166898074976757977810848058617379135599433441371228188318057971804032508603925860188880694275668772183818051976596958602922026325850522229839980953757344811366938301591288555794816093294298957313188849326522500533046370029318811128240545436552152525247587090330677969638196234419101597611439119243988534187738797186425497132187687175379355417225455499667162454198588605800922694201481568946072528178882231905637430247645135727094965132606852215408147938107717607986275976768006128236482664577913591420833817516352704398231269842005365477715637632098838557942924481640252531212404610573483122557850291007774801907626820876626510390519026487420919711822205508991853495309708479387223670899784129504231910523045539187070972289317599993420700039051770177968052817927235337698317602083199743749495897952521429254777052157232778069386035315456858955829586490846609196288018958463427359534668731782338977366003780120740358723910725172340041278444206296459021773538363149179836150792810590938734460319592434473449659443049904496779329374614971724076815388689797893620842970752622235451475545561114144461219011229649581433643170351636155287909494596328731843472482692152768171219711860624580124453392110887239250129219469057668486683949931396258599946713306651995336676347341237613217307316564675815686894585784620227993180978129811396484124254874166626523764469787540061776946345183002211982228735453283112786797826895688712525137488626009242074852637450145832173150163930560409008329196380546466763201978393271253874912869175891860516399162962126460981610063778810870897554387772476145760265850740436493073867945879507230363079818300215063315211718449713403674155962733185995247616018421570831958354388078500495187623482869365763851593937962109766590557762690621461917322994917417948491079727586604482958199871714306535962593428872289889816156327649458161514938626705843433577008834083231806244208678944490876846965)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1911609144309572047242594391043,85080734083956028483959120700346536966,3367345621852282965716307153932,295012141268764605510227029,3783299521305122734857977959510,22717170333585490824875045145941081,162184964378319173067663356096038966362,3763492480381408776077034001499,374776154674522877107835997,3723878398533818651929728488547,114094019684,241814238730091270764696677,109799773286,461828554846790343225611367,25151356598887265412911167240442985,372366714822651027402134634,3000909317625070300434263118955,116241765484,29856974740725743914863152077509741,5397335743342004957008384139956039195459458158,251482103818419518187279472,105504740465,356648170878889568489378932,305895129976429694563030134,3819512132756870263,34831632655246777521273,3050424501049698372594478257275,696981373615926283982748220930853237167229,111949288574,374784861591768861665694848,454574557099129818909021315,297428516934256594264888453,2347400303698572666690706478215,301057360662648111433389195,3793201823100090208032274453645,10385851611652834860714722671236242,3723878399124258614864468776087,3783299521305122770042350179480,9317956058027188911068416241286539404453251273538647954592,32470161148251430589602,454574999821002989960434853,304682956502802060767794343,275668146031837441188992169,3783299521304906568672933287082,3793203040733890052314860623019,2179007819572186580172700783788,116241962157,23909826915584906826927,4576057476125529265,127895220419994674564521869248765150071068923040946,30507002266568192810809319411684532,33649779844097590301878,36601258895891119215800,26861378024972473799866,23909718829193849738428,34684040540910610683070,33059484033738884519104,20122527447360128641001240997893316,3793203041324257920268679124165,23909772878986988360902,32321614270791040505032,3783299521305050712447506158793,523482737404368250154554571,270826244791502937268196557,307094610216265481500693712,224887063195659512342090961,37191554706249824998611,102822352085,270826244341085788651361494,3773395996563116707419159270615,3070293210325411401241468671193,37486702611429177890011,459410703171527897864082653,696978715322154376894088127588318923494623,10385851581424081578169382155883748,33060384698677232178406,30507259758095331026126583596061927,374785156793719442012574953,51628990822562457322610604769412302866191649642147164074677482,51629113452142761515822965255412100791696349053441585546925292,6302367049981213082238523439886548729226627649036902339821,6302385008913332604373582326765773146912373181135990428910,6302310171625420832587507905968319570737686467138058327279,6302340103178730383810011760074685811553201529106539615472,6302292212328104383304561724813522046562951715488508810481,6302382007354300432556596139834882679837813972264621053170,51628524925956544166604238104677328367039144123450631241733363,6302343099623131398290201567291568406934555102158433686774,51628990822562457322719499779449635735635697217367695215170808,30830530399284500837729461193282809,3763492480381408751883483223290,32174472690159508329723,34535655966782998516988,33945288098829181195517,27451890065298370401534,34535655962384952005887,29517529023204852634880,30108185121534821668097,31584104822205691008258,233350578013686264545809667,340930363327552033328272645,336094069753274360757032198,319167042423477278177629447,324003336069812544786797832,355439244338615427194230025,423142632894712303955416330,423138205676134613663028491,422944693235285405837634045441684319920355667415906407862989362445,233350725623694065024931087,454574999821002981101966608,374785746963422407639733521,1257898213499540007081870234898,1198400920284492276967687263507,3070244848864345375677988148500,1267801729533547841065361478933,1257819624170995367112986006806,3763491271455336935668464653591,3723878398533908715125376587032,3723878398533872686328894493977,3723878398533908730530352502042,30911660032861337989466484223644955,35049271596843900279592537636476188,696981374102595161235098419262847787504925,454574852247050402700891423,493256788495342665231176992,493257378863210619048629537,493255017607924786206938402,483583611051007752809288995,4090296556919147956344774661413,4090301396164705704361229620519,4209121874843481996410426234153,4209143638755366494641562391851,115168220460,4248709354123799555275068380462,4248735956100614165207198209328,4248757717651027156438692468018,4129867110352403048884752454964,4129915477421837873158001595702,113023030583,475112864947218479671547193,475123491568991181428036923,106578023740,106578548029,484794898125908214825686335,489619974782594029768021313,489630601404366731524511043,109800559940,109799380293,109799249222,109798790471,6302322144247012275083873558479663129930717853431362884936,6302322144247012275083873558479663129930573738243287029065,6302322144247012275083873558479663129930321536664154281290,6302322144247012275083873558479663130816197597766440326475,6302322144247012275083873558479663129930465651852230137164,6302322144247012275083873558479663129930501680649249101133,6302322144247012275083873558479665549553280542562848216398,6302322144247012275083873558479663129929961118951592564047,51629113434178348051395414889361025054314887671230229609059666,6302322144247012275083873558479663129929961127747685586260,6302322144247012275083873558479663129929961211310569297237,51628966314606424926065012488046418624633260164188108926358870,51629064394321040342951947422256156244421011835549522714826071,6302322144247012275083873558479666758479100157192022922584,51628623005671524557487092191065400360391997933451955680318809,30255578934535570724186,34682797512225863112027,769322778486989096849717159360696469238327042203063646,769322778486989096849311402228689134435385611086337377,769322778486989096849717159359485624957328747234989412,301056326636048318546351462,423138205676125801732085095,1267804147680352996499180033385,3723869934872273547237672064363,295011403236843491831715180,19797969280834683930489893802906990,295012731564541987458782575,19797969280834683930549271726265713,51628377713585477069970497286327824856683082234337253041509749,3723878398533530386369204688249,3070237586602510439716138194298,2505892906980809614469024879995,285340734711818994744169852,51628377770457986588105438450787330771405398721479628014622078,30506962616218127946426125511300480,2476148492572930182314990343553,2416735833167861145145346495874,2416739461273719756116578145668,4576066273292424582,34240472021809630516616,34240327906621554660746,30831778316589461103425851427263885,28383135660396857411769473436620740230307533482660551943725209238762952078,3486308759976618438091416278415,51628377776446855234710365375318123464444251394895404883907984,249913038346299138246847887147439756691,167502525477800362327216208234809529750,460619628919076135833965975,2357271183311054189456251098521,26861594155954623845787,3109912127876189896508756792732,3070244848421623515705372251550,2047287610133179675142859125244639843718563,696978715322273227600782983254887592301992,27156778182317086840234,20852813059522141571217234651485611,268409573888093161519682989,3464721784346960806952813225618515250679582039727738258867097028662702,287752387290192760381085103,3464741532812815929417001118599309740213826129027112361517952865277361,1049896470536797712518548264373,2179039251643550627919248627126,162184639830051325739460439622682809786,222468326869541567297983932,6302292201365414681391553741526654641827667754748466304445,3464772800011169806711670471677289619128179064668114476972359170790846,13827670812407430321789372811158974516642256319,252563705030938630862968020451947222464,277154422952952319775800802829289526724,3733781919438559667073521161669,2416739461273719729718365951430,268409573888093162857797063,2179001772729533281170834888136,3763492480381300689674970961354,85080409565402373451361176314947868121,2179022327420179975438831588827,14006153015856436930172827817199496164164572636,18600106526753745297329185781365058634396538333,85080896402689045958799755536240186847,227301668748563888372356576,227301668748550679466710497,233350873161523274177779171,1743228743095269751715900167652,304682365432396758633715176,29856974723800044570495395517994473,696981374102832879579058226062518505870826,4159633292952730481638818846187,277153449228916991009307096971806905839,6302331127367093830977846467401447911221463170399763568113,146231631894184049878747856996625683956,10304672454428764718536550725424629,10304672454427731070294098092791286,4209129124560900398920000542199,2337458098201018016701543388664,307100218566825491315856890,3109858921414632362678089487867,2337514919485481402737951380988,3464741530803996212613145850768802589640054304339491409048705269372414,2337497997032980166935141553663]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1205988560809825462980454085364309182131777076484813140335151762908283226724160757544470863139536289485033614065089669490235366776293827065294927285885781247020992666013979473858229686123561392383964941514921348928260054065190167794916070450482269103121483858658370005997024827591350218610220964828788657038423687637120543134375498266986901403795880225630364087966383606278467442683449273711094836718288801663068381410785872562560310230446097012298507116968749806379148618785841693212498395565279288447705653971477807170410815232232694038248804485298502439137415915193154431134907095991124617830516632130458010845151913472425238737071456568653150967459535518364241675773488155715305738059077400338651206996078804944299474094271910512614948609650079074443200185004437544395140872608167392975567396864568825032508612324605791155707131989755668846797138542275430797352645120903766853874840002776139684765550386926490308849187835437402915859593999934874518353377789946982375104726245035776566844074089582025304562718102071870413314778910788077223564681937605058616891651731463391762242841042648744656711327310732055568631245704421902932189823927735624689424353375735959132680756481440995852738286909637146844765607643657942908461406691150726809369956030395053943548063681717414114370143160138375851350524360805299977399644426914639267854384705865588346165874706278850935013121498909197831235364173390102995494896885891591291274716226666104735091178424401035860528209387373939616335030949889767204287321498408309970721985200546816198400487456757406205241951541116702823590573156334087441578226693780880557107022146891866701250492520888455395920218246678761343361110535580216683039711211707350488688552262827532598444554812027305631987020804264869462699821189046903703212940711508915519407717627310244286683757540032766219708343606779896280523913706924324156642694262851190669188337201659129872652826263310482833716715560689794735581808667493450413613690429510441205984115207452212267406224918172991011914627873912178551514268182010679596818459761285405490469957453308229341013820942653079603887010645685546294197253246855820040826924631409580715838417693912549832691200479332691417239221445111945998034465760798587081732318448946326521807941564310792289254552562693963884692581363109251652674890291057071116329315113830579798661106115334647225707114385869220230563562040531477850380623816491605307664730034328964908632468135383351925089382233401381642730205503078713687339318142353752872034419640642679132224254112623580450145008953186315949546276853055885346979724719798799881656020553091098279455896528607411181420487552194965249235714055647620242653502010463062227100306567474804859220531698846513273418857571961593168955594752593155181144187828524819691649557023281601530457515388019470115875752218307206390324579149477219987424262116838876915146267638483885486129451314668398567754393142626261507331570401078085137891676468764275833558675083554248379007166114562785081156194752973936452167421038624950498466337100378699824401642514642260177841897913579694914229442708922674328060882788597598903384839700355363463902818336199487108104933881356957273149632909175302000161213338142000501317507946603965002253297769235860576667781185765294666310089338732928802283798250909141675356270445866474581883071940958236375168800010257362742442572820357051974862449189517555138976565830217265147730564990963303876605818728628529659000844532249785085168533373148165510892875370907422175137240673823830878911620979217736287346583722429176283605299252392230053983193313816303352155457535888041942649142180065691650389093622186470433896709026277684080378347149916194576758434725679885536523252134842080748873145440244356162115098188904133258840376221913562749966026237537855055859993820657990664645063141487184103026291243712700782529067523578560978297617906516789569721086569507548780435713821246)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3464741530804069814303282358985652261033409042821571848101467954484737,19148892559436573398894741836928514,22392978635996709780170508754621956,4040787420632753455921579234822,1125473186273193690495435806302118689965776031868655114,9612937585880030404177053209725538007038655396531092526609,422945295689956376278911080240464788693236638264400745052071400979,2337497992753065312660327667221,6302319152918803731445886799915584350637278039703717025304,275661947511497510402856475,45677323562231731524274072920384882694458347558428,3464721778521638733064499560264774114399239748803340280636741287155233,22717170368644487545956448611276322,3464744821812497814902150964083454600908795254797432765142159727138339,3464767861488580067529353002693521749742648367674122890500329331627556,696982703249649489134464017534816590239269,37045314008291889780263,28383162628575065356244838658589201381594028620891913095530237236199429677,295012731672674566862411310,29856974723800044570495395249559090,2337507670653596706381431477813,295010370201160965587342902,3763604910925408868345193043511,276876482852898336196400696,3464721783543761513017976544020445561134129938182958512666341679699513,2387033729982698209565729756730,36455018197933184128572,6302322144246387794323965500313971842939386988569732453949,277154422952952319775224271699652515392,35126023839124121130563,422945898438839553995181140795485265281789206398873570929599190596,276876482834883922386097744,696981374102832883206426034821534257518161,696981374102832883207163850541287111136851,34481294777909059709349235788093013,3109856503562993133419739551318,10225193418219527299371861103900852836386578946086748231274,3783299521305176813237878625899,51628696580425455763297601187363229381085840650208468582930029,168822178809387606603971444087015478895,1862070986719092325309359887985,14929656121781454110424799922886260,28383162633512784452453941295422447714336051250024628434312053902613550709,295009779833293012843763318,67797605706495997293460516603259197048,85080734143412216745436372754323117689,3464772800010801971858151030073373292890583523888365508463356886259325,209169109619915558012524158,3783299521305176784648696469119,696981374102783355926363648201103472465536,85080734113695610434880810926968804994,85080734133492979066594167933251491464,30587141469531504705757496295855753,2268172147088005049414071228045,461828554846816746537981583,123626479682905264308842688850356737682,3050424501049752422387882268307,2693894148418124077380078540438,233349544545658172999472791,2129514395926921905593511450264,256319134955980041069696666,2287990063768852693607158781596,34481304692310739782954165007095454,301058541308287839143499424,10884048717309465617038942704171330798078957222,6302382007354300448890149752039928926079795128989495203495,167500902667128020416826783050263828141,461828407020607583086941870,6302292212328104366971008112608475800320970558763634661039,2080011867345974132072969990744461946951345,4050661917871631396599383660211,3050424501049698372587767830196,18243686561005654557808087485114705637470836409,84415795567535305761764876140239886012,3763488853161210035830299432638,23909772878987793733311,17525824341162468728607610947966657,51628990831541923382371672298855742478400492514913213618722498,5620305079047159135321445132250311042361595590,51629113452142761515790277544585808934308000375184023021295303,23204334450932379557535878146889417,374785156793719442013099723,152367255363134031826592872712167949470406375839437,696978714916545803743622939935099366971087,10142413177601617588666006243120851,28484673513235432609492,232514868293735083725511005509111023933433950195213398803605281057777862973144,301058836456188616423282393,6302292201365414681390889127479242162844721831688004835225,3050435381382074904257051629466,3050435381382074908655903446939,10385851615279612319558610195355548,3050464403865959064571037161373,3464769504381372560473980287011442317118445721757360204963979994732543]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5311244836368317441422494923659916369096697392770522443231456149143380718542168234971108925360257499229588133009134888238551761107739428285484363352656733612897932826130757713560098450359783107873165605776716947552588184073161352507066866566390834432592894901462990405043950020437405746013039295016454653531489397536001396206498800819463060004724429142792187118264471707746541341977037505798786240196561257134299052580979867113906340072632518698726516641994832123788381834190013701192143273750713539987281547723012540120946568724975779113994067523005291646943970845866132583892444416117632032258102893600764783503978245015400103861490116004078902952113223231325708315475669570467009189047708553618992502460550909571438409404967340495921036902477111442830235951937628899532720849308322026699079562450201961467150044466834072169544044807733642447262342454248416884339472840105378869894335787398025489522186293907397967542551194451096197903919112999664753553865180173445885823217983577375893899200408035057814312992832767503409051659115985385181861753268744841335853992428122816684626306819848448061152517651935302858259975473449121497953156828972273771340932971278680421914635778784934929870804135903462525016403437818443811710160790764346127821466148469966180264031590560574524615598392338332344713366298315765628396107473687126720574001004039924269990335085766818208638202001192800105010395033679131792957826225716703461069825355425297296229176629084470039129097702810102661350454328527296357204155821081059094526123956579384319801420804573149577950648429716402991199149944076188186330820759128862068371477606765081058884217514171760252479902609741152052557427593622939431960184484058672636332363783015154009111677727319707363801242137186866896832954806540890290004908798487924673803145008979681902595200985312789031232397981456033845526566430383298863269710883153545203234844592322261494460324512370566797847182091498616213411208924067698091402631400675696442602172072966958235462201658603749301841164322210632538076057938147753851751759211178517735953866526539106694112242543661921142435789272835548772486582207681620728749014353478111030918145210205990374076626526300904619113655395017424524524603811355342558787521406209214501634620433680733588691083050559589818957888399016182007797750088976249634869383601227298724677501400374783330390410834741606476059855639439678685384498372035247870284392691905466620488526021395062841328518725121642952723847321615272913741706208347516286707660040393585253323824111657602187382646998637583763492475463590659259605048998534668734948107001611996522583429861446071849806125690928512641276940307898186548414793969569743919541680344172515614807673598387731626512811701114793351466594791540604912025434516078588311421532821272732497775676225346209872189081757718728902369536292630871190261961660462803948820763152555994946741609115076549815367240528563425008772327922072482104847331382530021820242594702976657086909803124679506744816150113481585033328661529205468090219389355042027832071512585547033468087444760531590723672758829658869904069671124985996474631380791523902097916994139821804343745841911176635474488818122615780964235851421132423623516116985)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [769322778486989096849473770444243428081604678584244228,3070233959825051595825124317189,51628377713585477069943270044270496533287090618165351499044871,10304682343441378528099473394309132,44214974365898902536844484252674918008472383723534,2416735833167915194939288623119,44214974365894249751705042562472903095274088568850,3050387024349290319090063022101,2466271568626570575564973414422,302264220284781517201020951,6302367044865957427803613416463867630515549144957217806365,51628990804599505805976867345132885810055374846530673100331041,2248773312146818621128288048869790425094187,422944692965566190644345538448389412344736628195028372403875354671,5709671412662073875523514545575574218505492530,285334240503053958726719540,35049241881443712377145271124760629,615300976753017211059428764651775691266103,3783451845220452324605416937531,4413800345921787968,3351078359224916034,3070166259093691409269766527047,374785747035484401603123272,36158464879360094443594,36158356792969037355084,36601619197035313535057,550804898609266247932789832295062168526313796029454428,3723878398533872664338930374750,67797524626382444011397843746247809120,459410703171492704633395298,2139393735511203366364064127075,422945697326363781168237049282641815073968257482591872928764532837,3070196483124643542324197759079,27585225986602111447124855753578730,307094018911426702230722884,3464754695844987279223363152029667455129270916895472754019237321120187,478752777568851908727478717,51629113404242043523401929130620126942518105673940822861945278,1388518230496991906639430156033233550907840,2268149173217337386396398393793,243021246520722781740603843,2047364698541441415172483304642159219186117,10304702158946406833337084407159238,455782891505949016371009993,5575845161403293275908102450942037030537992666,85080734083975374691255843334925359579,1911606725867474862646596966877,247857539806734889492552159,37192960029470452226529,6302319153284179157112166141671551805058636196117235505636,29518339688731844581861,51628794684085314006214049533422139300097173441834417000946150,6302379018949095141805002190729681736067151238704934558183,51628377713585477069943270044270407395559632972712412888570344,276876482798848542256011753,302264220284781502705277418,459410703171527889005484525,233347625940143951204358638,2337507670653596717376547756527,4209142428500966916159241984496,4209143639198070324804252408305,3783298311641415384663353432562,3050424504739029172934121658867,10304672454429650288379272804375028,10385792168770284481460194453002742,33832327020622881016240913838643703,33832128924828120053757393903426040,20608176124192823071773857920719353,10304672454430092956103678298135034,10385831800987052239343518724266491,15091123008167146522075523541244412,10385792185695245956060604315507198,85080409565416877166995646704291879423]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3126956801379587788862328623663284150621949905913756407509243704886223909915950123253540937418816141450421028458083781388512370222375779914257182968088550306837742184886469222801704300051553125487530827298747555268069401479307299137780103802756119886925318367792893308255502867110983459314550453963230224227044969511446174126536392068840799093327043850235034715270936165648519371264667559910252385000020107258005704000223643738827951080002656034652753224580810313041172350905754769481032654294496962902731591771898414855831543855680069013168694005848134957285976310734578133129663708970927287988145678352661079666905448130188760317295037901751336782271664036096783571024150258885799730506692232616832106945568656145475137124837870040360384725224710559606212928623396775790346114178828902676759173580536053461265005193930392894759356192690285471298212217806192210723390453051499954362893968833130434652946672380501655557948607643164530319672215311063023565394447890210807696301992211121467648212806932890634641662486644046799664767176909695111217380722155501417486443367993909788526361232338385028388548945364636410099789617359778765109022558984368426481048439256302917971973511015399578737169402933584570178505846693949667395465844612772179859690043944278244153494664297985463570574740379146785189512835900822608006397354760349058355419339892350017783120884815618802984420783551002514905495817406799653381244229204471827815251292179462877383815317675849335287777549732162732956206855942748785395122614408582790436234572492167539672540368608598854059802174918462794300888391685479661102804094383690361324175059511316977178005326406087150631843966782253135548128314794149333176901473785439827133173114280912479701928954625936840597722601842420417239850706034439766050419005771947785180158717205797226811201644128230131453855917739272165072437672780882493412438122255339601310348900928936436181162230391853303110176779545911889972867765012637014627437252200080831774707463749428419470600968557362538895070491762046917901751440867533358784865029707085915715567801716398401435886872283100499747069296940121772236763799937507503883115574387247360627522749907481609885775733238728386268146858473392571642981214837063188721052828435520711448474892306960505788473871394040744597433037501308037447748856082450487906071968919116716876468913769623982817866867701521133847253599980017262872655823883588697662506683792516011512466905074322865531823948513082028732350668440130944409771056011803539283345807831315579364307533789732745453062674140218541610582778935731178886339611488427823237712681877148095478370368745062535969247488501831408370016924336630271058734413803998005625422828408504384006543895515247767674866261302792756494055165817863153928553688216478213764316477652277637960740878097657308335622169140406434522332743177866045247892715999240979757115368710770575168819433726019687214246750585841933037501239326541980531656610827072538217710645548186388127285507093606633313988399535498889522018354682452295247432722293508612430225919287227557378714624589403693426352228746548254703220497222743247390704163839196227761619864)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [83086648750910034172654521025814075904,253907698650631607918955630976775789057,80427462463830570631743914838069910018,59819560017913150879960194246011722245,249922448552422045979533735536020298246,169496854308714830139764693340192053767,128617809089700860333219428829049656055407378110988,1248192555934793988723529972610682611881254232887859725,9244375313765968602896380110397918853172734368122965006862,2337514925536680037839022496279,28383405286197628613111431275499658176896962057397941954061155778916915737,374789290035334453138758170,2060180080992452322434877004316,3109858921414614328486222699038,3464738239794930577131833397211892865299058161517642357925108379949601,461847149182795861154798116,3464762922363143275649811756397587231688653381892212424856801650285093,85080734083956028483941093107697523238,146890079366030557442249367263327885863,3783433712218764044866278070824,3070244840157428127491186432553,307104350925728376260303403,253902993706008952314042989545632242222,422939670867231326706739314818673125952433757738359882010445879856,2198841452436749555895296793137,454590495212163070087043634,6302379024064127756104203765616444835389508666514958850612,212796772756690750714386997,193451598171332083767286326,374784418923954293264587320,430393531643407235837729338,1862074615858022673997233527356,2179039255333403841418693581374,305894244640800547561445952,19797890041790804217986280237177411,146232362179772023634540092992006527559,51628377713585477069943270044432775628037264924172990467676744,299839283726515937513871946,249915472354366362556273959669354404431,3733781915305984529824146790992,2505892903733876423708277283430,51628377791410074060881264015951309317947301741163483065883240,1822460533715320677875035839081,299839283726515937513871979,3464741532812815929417001118599309740213855844424496358866015525149293,422941679662461125155581749117239428490499211542524408783229557359,2337464144601003531920529037936,374785747035486605189782130,10385851610443466391306522017340022,461828554846755158048348792,14929656121781454110374215408589434,422939670818191469399120134226349587603593285072708385003114207869,2525695110135119790055116446334,2505855422014891020492617423497,1842265156787323341012868405898,2505855422014873001692840204939,5149866564130279539921698941680989568772739102561544227268749876796057,3783298310312817347042902776477,51628377713585477069965052768700478767393887076007941781199519,3464748112821882185508893730221954325634620690038617541931360618683042,13828062750559752122444583633703137888890034855,31803828511904716340441233947302568,308308849382854663074552489,10385792183276066169276841876658860,379621450331966117467986605,2505885649293406934004113480366,302263925118853128749947567,85080409585238430070431362307766983348,305892916078840100493892278,2337458098201018027696659274424,696978715322243524299593896481140519770811,468285033373239776586210792628156408994493,37272306354354142867972021413906551431710042626751,2387033729982698209564119112384,37488251812312496773826,51629088923229160256874854336051352159460428798192230046505668,73925378780312905737245702678320342881428568765295043054967494,307100217071619417765321415,256317952580916271517440712,51628377713585477069954163732715619821319681729311730193275593,696978715322273227605948756215245447371466,418007978647011427865684026393596918589211867482779385282102434538,2047307549526969251736977843374402010094315,32322569069099636366060,2387033729982662174168150743790,28558900518836120726630953609337583,249913038346299138246847882733287086832,204721233600970220444824428248038513395,3050483746679000834445918477044,34481364113432920647118142201961206,51628623005671524066832583539110407644683568812037421844011767,307103760629918017554520825,275666374730075200696228602,24502408684908899884795727566805755,28383162620341314899998768723048118714511330741398601993989078153216531198,51629088884314120419998860847958886911086312557739067798067967,473913974660849086315436800,1822452069906255648387078724354,3464762926782664366838438019573451155807336067967935546801561980508932,494463942418609938515958541,33945288098829181295378,3793203037191682791815397776312,769331914433481477880915144121261807160040979720182715,154868611426354835881235007183481543613,51628377713585477069965052768457089841268996784625963811347399,85080734143383198392956350007671036872,2525699947904541684425098730441,10385792160302638583755159471168460,1911609144309427916661892881359,3464741530803383166503755947621373590894475850342039959544222159608784,16950613574683404096775558293548837881446439890,232516745595693123675555581487436992687219832425382909987123154545797259205593,696982703249619732628731546244187708300266,990987333370165581451615012543236130839531,345608983182018552113183936275393849092612882877132757433103749849091620051967]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7435365878626178490695214422878627313857777471869674384486440508904043177028772013416729535239458709467553694879139769420955824474305510403645249137230126708928222534421843501164853312730064132063241038222754315708714804131017365167959186352662011875042170226011295544956330549196021205531249702330325840761755080891294337699657478577930002729097871736534142615173806774934211256893892311752738109353842120245257006120412468241061624092004777367723366363332273918866217161389768024621731708303764640492350818902443531724858213895430614185225368716257913295845650231277986885625260005788230717432117655292245838317594934669389551332709516571053846446673834648715558871796526935498060574362890172897301714450922040263933023216597994413346630046327807324792886286157710835703864002425841952892239458532579657739292496324402130807302177641523523737658406201019020611478245570060975899397464298379610754512569139279142259788996887514831200098312175164288605771328854474269184893314367348902872523227631859526870282416942536836443417011358325293360889457101048848048774694143065315635971591916058906633565097415613901564870709947187076420542820837154408459938853136883574129169591257395500921036867424695641928455842883937393008636540970270876001840447974328710185646012386083033270978389044201146238906285492978634317265499612892924857350181501469311052191122132752640578636428794423293223823905553351882491048523395395832887553393059638503772355191310752189150332083512475478859237618950475845225588973226364195716301371219756412048177657069064797969504784251080189856829493294531580690256748992221299860929034364290364277321755751707039987617715467194977253702437761629428955423008899413903652440998066776422131376535180798439403396642579071763244675374643516074589666156657430265697582349698107188934658814037851979201344871195699905413408436069156795192305291688355531393210720189310688358886104604987699929845694596096419457563071181758143752451167653963889309841213363869873051548308501482702600207257775688475087082490374155690382918194493464002696183569674201807444835731648895288881588006998406394281487073427434835557659247038484819141042960270705851208289342855760930800162129956654178845366899759629346101599193006720134477311699101674572991119375203563741260945486602365828954477800600271136304773503590300614275712502939431379456507084907770045131541742836665000372412269622154851251014736627720791216352642658494856163467026459224475686372440188242604648687564623474630913059208338679627458652985380411848572521630602369867671964043317479219843626985727988539835983890762145857941588898131156029358477731238253486371076517179390043127657647528186927132642913589903867229692717748480210800617316721203520344135752110761691103674642893759439264364768425538170588304341877593001465338432921820795071442190001354020945576801779610762608329801611665824685728205729812971109881740676110639486375998240115355573302373527160940900528435175521349980631106804721979007246026231815874045417723449813409544343451389824623333811029846464592511656639254103186194264960693808394273994235413677021550206894277280180333622250277452535190873622830049633170791710067799005111316546566409594936841861748267805566641787620310491775142730807616814194554387384180498724513304435022)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2466253429425947448794586225693,3763492480380958365525756189803,3763488853161210035821708483692,4278471909355921905637561998448,302264220266753909519621233,10385792160301605530045040577780851,1257898213499792219662293146741,232516303856975216162607092572088615860503174497089138265876624915299346816119,696982703574227486886433140666165929942136,28558900526089675518206931089726586,212796772756637965832395902,304684285605361614125145216,2179001770811017847712174939265,265991427082939928335195267,2337458098053444077306006510725,6302379017852745890004670165746046358382694530313654508678,461828554846766162560097416,3367314186239072009213235207305,422945496140241408815759273988960960611160584584715488180084317324,2179001772729515266772325407885,2505855422015125207673240853646,23285474029140240649479316111662226,275668145617477685215927443,6302379024064127696209854564938342719025140270864014908564,17850679645947489401656219202362519,10519863597995758516022368382692601678967907553985371184285,3723878398533872686337485446303,28383000809649264501243422096336317528591876296163074600738092100945583264,10304583310648117730904779124874402,139579116047406914187329197901857014482057622166691,3109815400085126236027799542948,3050387024349236269293706845350,285341177433676756256201895,374793864827864733374979241,45749042318667342388395,3525789855851890215112350801070,3783299521305122741461758975152,2466271568626570575566047321266,19148912316906225125729595191336117,139588571568818932842907852239720156177231732579511,34805823222997214465552374582713529,1531978879875403529787747753714545306968126064877669522167195328320468186496387224269802839226,1383075705656973989071878486041840010960063,51629088956157523164520156070010124345581664275443700343381185,1257893375287558382342231792836,3464748112821882185508893730221956984820808730670318927196295949327557,422941679662467111466288256495592715391261776987408169459061759176,3464769506792270118236147365659032470071320135990871824794576838073546,1383073712788734093864703583530619246288075,3783299521305104727055732284621,232513542632646774794186113813186934967953422027099757854847451275896010448078,12583345781375569936058651812588442886334520502569680390294895250182883073069064309110851248528591,646734919404947560043972832011756378250913553544172759383730691280,640152901175662735875352955281526976230982610081638439930336255185,659898955863517208381212585472215182290775440469241398290519563474,666480974092802032549832462202444584310706383931775717743913999571,671417487764765650676297369750116636350596784381946846954342587604,659898955863517208381212585472215182815717633322511787910902324437,646734919404947560043972832011756378775855746397443149004113452246,673062992322086856718452338932673986330637327394310037197308435671,653316937634232384212592708741985780270844497006707078837125127384,25317308752757778597798351945938383285290259056055853216125035609064756757293586128089,1904750941246642379113972644393552178833705068528378002578188640635461983831006427,671417487764765650676297369750117609975605373223604629644210609372,232513542632646774794186113813187113395693082079543505460676334121577244400861,673062992322086856718452338932673986806017183402676532955570183390,370025925411830668109362374574403555629349022560934096027145695234905159703776,1904750941246642379113972644396542410380753789012843254027281587111915682246302946,127825671869992913876596030691523590431764048445438088343562729348507572606222438030777571,3464721778521638733061941173945413939311094706395897030623536784612582,21371262565424266422493194947703107508632699918808223133102982201237928829622983793895,232513542632646774794186113813187113461035272707882410785154511085466946837736,651671433076911178170437739559429241656498234855852616374451182825,232513542632646774794186113813186934962512227713320212983649965514753824660714,1536052951828072501960284645091364063437363539365071394033821703828228437787762074702191992066,28383000809649264501243422096871617121004676542975844314266628854928055556,232513542632646774794186113813186221338645933554718268384230534366512545996037,8578235629231980138308195806711665437292973581195877666828955501085171704801359648942486309772572,127825671869992913876596030689916382632370905408206577587548350431546250624762039744208157,2387033736918908172859996249374,1862070986719092312114951920927,29856974723800339718409384119147809,960920767300552674710435759103909520575217575821206316753815179974664585041279621428270882828702802189606,28558900526089675608294316799991080,3783414369257986184012598549801,56377825827973983313194,30993740473301988494159119545900331,3464738239794268518103898849659026385678172590445809300697937592458540,1802649865276115912289163091245,232515089041719148556998502552737122220672350486250533255764036542432883449136,2337458097758224101338476223793,2337514919485463383940321647922,123632240709327660184351643127070399818,1862070986719092309915387731275,156867889868458060900203347353665445196,270826244233001597423754575,86236982695515229826931159912013763980764968590678,28383162620346738438503773856974951493755999143586282827579129028414938459,28383391799640267375818630527600592331021549087030557116346229258548813165,422945496434573350343587549215265404369263827578087446682554211694,13738456961186839459544703694844441865818873200,3464739885298825839309941183083179168533066624243094725588983383203185,232516745824872424637464170244778114710300701315277581477677935049588996447603,28383162636802588142865834646219540507769747997859009757884249236974214517,232513542632646774794186113816110428946129193277886203268673604584362836434294,232514868185836051660789913379210277728591169655121743642376129306490760994167,3464769506792147518592512719141031076579597190048003254909888166763898,152372072667166681475354252415759170083832819522943,422945496140301274480630668066479201595429739879635993180761365888,2052704211132532216473687586932720577355143,127827432762024333792569109353779518056229364978554919538515811050007990156828605525794274,8791789079520265547531131362193060356080898518629576039168059758243781020124449679248085069393832192414372914065973547934170602629141021906341928447]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10150752957392910476601154586167172897870152647549170637631901483854527044295897414726084197888188925506946064541831490163578250047016847843834902161668115363565817792799698987377497436304971487486048389047189126124895916154654615689251445852888640153046589093139771949651639328569808843608471282648055025553726860923941444035580150856959160093293256545027791876846054886013958233868347415585416282804280159431185594193669937473594849906233557875085724848259986366610562728760741901800692441301963975742726501859476261456485666907351859536129539377422175373366723934570035429695313449897931585728326806210561492951010388783339125016386258865068027200065716925560348192510169552945783909817089485553371057920102760561784935587069688484564190188390308961179579680472626100894087802503871447157518667412526854344355850466093738234334282271087732860376824550477451681906525165415555807235651377958554337346655238647065689089747599721283976955832148805364414775199058071300578743307574153533084104965126398290452746399690660922903493722235681634278544099956222921690832096317661261496264918062750466270254771025048769678837739269802741196836156412368819348624319462049222720107024271245305473379095963288797514842799817241471638975557893180575879765099813189385733859993699507932899109802501082461327019153090618705303022121371694213737500906662094926152318020831772531619861021969606656985955282950771445452796135810825770516568486027925502706926091749773000183271241451239546215833565973872073299380468822005602393255615648003492800773701364513815957982834337099604012076240658563273252640855414748695896350271260542698277173321102423602821687483578306938522996255567302357902679493161774148094643309053893898756620997266424020694017276279538760044943709939817943112268771940986694279334722586726587515419633803299310276407936711049637352596240083325511677027415881964601387771420662910906581335578721319051198865105678302141737186944767176165344378239127062036754105601583021165241380624623085521610779126367852991464148786862395443009364097483719936848324819724194179403130727166914044621028175366692042723565886135955930356377067593325550430705029905369332493086502206951536521744561942363595167990013862901986701566431327669329148316972486713977724257647396997560782028202011144599340147271282935156953355951712488253911092733841583344564746194379117303689013620722767207330927949300637128276435951402054809544582829889398446636448447950452105080190544983462511825893961911595916099614437007902478550235219497197703174153353856345209481980644133247940014164392890503043415742911071542602997919778093770509203169606814741606249337721999030529093578356713160861527352341313542337243052138809514350259657993647018021405461376210763945629137446573880286209495585501953833590279946155881416520663667523671036672664162098874425114487640583763317965174957660438424893199176454341902806236148719825755748911593027199653238802361101169857460188007007994532806536733286375456438615898541948013981966301291289971986230650884398406050360705177526023236628403124576338645030103674550671655909184177986525705140064872633642843999757129914334462295937154854641559289219953662890515725318140076742440944561963472508915654215937605021563075035491356117676)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [620400217108251918992560835119706111814990612487031565344268688946,1047147903958981950477074683436482597325802439110824910501581482066060999121259720568517893687,253900721957327367477829485521316716187,2515719046891646965199987908253,37487819466750417215324,232514868185836051660789913379210233127100772512745822156332902313978743889865,3464769506792024826149735171826242186866272860753034510941210151231434,232516745622653070342706221282103963172747736404109949828449742009805005135863,3723877189608089100496201883640,64488594908705168791179679800535860590553890677461575659181747374328692770759923405878611710229310832371783213055]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5580690602352977818011058913447094675877316098862324631700721117214831074760667717070861924932746203815098984154768187494595229183527041340841986603343232894598809161935450167253707821668308434307885426558819069319576019048246080017700193543805741813724897989236341434693434843023888941122016650574463166767286534354885344845648151535350203787075359080386852468553191535991942148760677276861434002312811890272103223066805679064999774659820158122619315051796188910923756347180145766518105215624840121623770990271901753516958412082378978487114873147817170294870098286983548036684865679732945553412021439261608297134335349758961718688942558969000938330821321273845644585726718335516340788620143382584184065409489809366794544413953380342109814208451114491820222639740505207803920408640639739599794785707524901336533970468777485200419751088219745271528581553095666373610967183008667477957985983400707278487612945055914990872723140913078691325952663760926042259035887545173719277418081947126958038850919514245210325814613621680865111607260068282059828340535655798568925107507075579105478363109708940580011121675202500592358051211641150352785907952402333627349749474622094402910337803792473502576492949696737714527586641694579912630761276322812602905167480403311473497142101266948841993127025153279634460545979160149272348630477580537496719327127523265844541633191881749436738442083148486072855826210285184186637521690965964241881080734699824698722582162120930819248335341244945518223290536542754858554665783677229407211262662136162037329632822187184121008768910338531789823681237807716341660801526051139024821265361045588126066458764119183592603119645095854677863522763819955530970854852372291902271108962985775645215190423634256541147913665329245241926811831552409198707603700036484337953506982222118028148058476429823069511208359804172611255129624716919523501369356453885952851133464966965165956506844105704041490902787984950693958961526812180635775295456605255852051941699680024477000874752097519550650783244041160234783736446568915197536836239996196023321203521196267305870502937583379090601570443283257828325523388121353325066233387650389048971922179811697950881444776126712792534270610193519278752624176264738926287340152202150408687759205280413369464032237695640657747267177033094027049424861735901969631422016999579974908469435704425279559218936285779669497644590315567447023817380312047787162887674304122641993200448067936324754292252307218495098335509002612348808670736561495088163392536418823081367685363095367196317298795772400560774107099014431291294092347552947832958585241468825059782836511147974939144440847597249533165945223995678206518021139694921454280885980964856356282930478297250496065132348807705467722796808597887905668757719945)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2047290263720858112523056455091878822060194,42187706893355852960607089141452897955673869075030563040100477160314380451,3464769506792024826149735171826246839488895508696491076013984167764266,5709649635920062369688077963029934654043496747,28383391812806715001668239148934179256629662738012336960424625959846945069,85080896283817785163665322033730822447,4152254731433869747658040944904031039179216918272822885347822067392821,28383324399773599499219143860062869337426994239333747423909342371223314744,1822460534305670535827316449593,2179001770811053883106263671113,1047162826266817209648740815005793989583310939950015152892010004878279056996737158878718206289,3464769506792024826149735171826246839488895508701213442496853812978078,85079760340128170626998182576533316007,46773717399172954964106929887760680449160205869482,28383391799640267375818630527600614109757970642573536359580531355722981861,28383391799640267375818630527600586886503678352015144506635975694482809319,31732093114755835896296,1047162329672170565485158411556027288671562516321234358629518702966512692007649502677479236095]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 240850403218073399959074165623344293831962628976384216716766648314135920566944444434778619533232471552271718053963055505799659517434802165095761110960322423776062336627249481082887598719509811109520480824187935486222754300008373911928738393021695860400512200427757867003890232795234724251204249003376593156484115571161148304707847538129953160147039347806284680631046364714034046450341243885421582080498270084423548024324800051937946356866606778524131009153211043756610344115662709418203627083905046218934534166701670038010590569001392463813640264777622045601857167952201915415745776722728072974267698815695040704758159450035478052240808720317307429774399289226009129907678641519725529321095237870806249484331713079687445743179868973546552416703093710633483843712163043141137274551485557371026987325842757310937132548889232294852363869955878009352277131408712544501996106277821271933378231194605384795449903726495442391341392771992704278940226307406696558548751093843796373291741489859623115680111845604076635468620114163709620688573712115870856490165066151014843892070922427525528062650587023073335090276616869728916272377275027651576962782579355822817889036479100948929996799817817896702015699808019833680261175041889795490890462921789435938150142383013155937783912908809044617067382096724097884964089669079852050942678603852121123943545681004951109790334191352746489766596577487582796879129618623528710360930026163141808152412908067355324240257673680193037255094677982766511660264719515942614743921730131131145661165239548110058697455817025500740481617910789257749820427208741093977711792169208717287917336489773230478238346503187565389170698638931296181650648680663742166447434776768933519852460988080839983301818356029558433178090758587384823027838998705322164074817256639353007296566869191604832537154995907184192443487242856635280413069892355864944840129859583214393964952718640622551235975760447784207052867211783322489836989431139625909103302811828806821887345502491235279726203732307552891457652528889669109022485312973823675243678560689578840001107084144772956782067539836137395073602716205657903715932301124531695019250535633964006629436992981428114226639861133554980894401309151781214332262066657452308099686789773959275372894102548129793203291520440809139260818683622513285024450243724221418953232195010354191492162007037740593552365568619563666707227298196052687814837665502402931424541578047467149913874482432722266347465794814723194019958402913481464575223939611939638315820277483925674795994848757073441686846733963824714303526246765521026614732803134086683793146483535837994218460839950204540755347449330645046852027763185868684814842350605130670494420338568367219040797414875422959338059727684576602779514749676877867316870712304347626909460389339863927468054310043551538511103116)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [411052931922660649335398966,1822439979614915722181572043319,3464721778521638733061941173869175398130430857809132959671698998829625,4040782583748739252703300100667,3549170796561998396,51629088920236003788545790949325652590702709657744067079184957,2466234084398918037122417467967,150907894869629232363822154123395178905048761049668,696982703330749432706229756585634296472134,3070215825937757376390993781324,29856974723800339790458168908751438,370025925411830668109362374574403555613007490254369833389709205050416523584079,274490611761449387114373338842778411603,222465965398034567656088148,85080734143412214383964900943617303126,51628623005672254817651248990569489667970040317417349243609690,1385312289579320531576419664149069476574452404159735377276287341613109216953461689605708456563,37192671561571064390260,459424427603199307835679376,28383000854079293766875176552203904505605536395446891998766911930699752083,18243719232099670529236393249333043875270959817,1911609143719132115099280384890,28383418779336204144866103947281364788849385918443803929465948929650861036,232513542632646774794186113817572287455286263166814821836640045258555011572717,2525631030572381333703854171118,4129922732009881355041240916975,85080734143412216745436372754591622130,14318835248061309378004606948851210561467398165965011506102319451190056920788245187960730292528116,1881881656486534715200091137013,1822452069906183584194627412982,3464721778521638739053002608431132274479581812033196146804861967934456,301057360662522765765616633,28558900509164714169720502517015547,1279386418809927255090460488351781209598021409669116469466413595821471257702220985322466059262,28558900489821458297982277487469567]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2175354711665747673876626344767290168818738920897232896379240451824924448920426546677895429497121752182433179207675415048674670975339000880281376959858579865798201412106104069129828439910131581477412021843381466563527040826008220848609871329458236354866587610392001231361213388542108559404254165840942524464687854217955089229371981301881568580460795765864593047833539300302157954232213478555277038010746816368033475997052916192575146737523824366556736297031329605554981515888490215550775424879498072019665083346991221411339137339145223482645355722341407549169349697714944776017919152672002974150032659566388734977686617929658344744532366371710401844665823789340709390113012431603906452841564805010610896506058756595643729900882753333512044834269304570216630329386475540743024673993360325928146973049792261209214039293923036683637478442703014965853083729503374418007509464350571575274775782941564445569691554728720446189267941240207283552834191766030995562871533335071947193333302385265729346877090573480695414980132467209054538097542497893040057602987312668965581078177292204454376878242359461979755055613432486704819644341802551426428360017068971377586731964137728031741858936778570863220152407258689595931574294337215511713075614103712306595023501441178553421355114922729501159292094800165401478363783821132172911537189546851042662630353636600683539588770860598647246214187259026824050309110755398922064049804567332817803532739246952513194556466966204754981628010329881348292457920755405783528424220161227618448813525408308292832607178866817653397772498272864057289864963208497026822591702389144081910819801791724327617739052210895658666762069206573239406199393472788639122290869140852251668519357691743892760813687386584358843167703453006548603716833479770999291478327236908248072850574560498686722924917842241423657546293634836416485466105362179916345857668325980188441134407705689911846441707761708586586400029490989414005197997329461822025094021191354378491273896059358803406844982930578109911749003328981780127012881919877608700211487762417371263870966057622668379929501033054130218007152881612703507617927836410253829467484507715687343489115831931151885620788926036175047489016859055452484554498678009175667598631983842977495822582385828404473393580516872944451559000347569803701580108821814879142785657322561458222457876730419297035471299149706889352889327557524705631236934409122499178087913265657582086553675897862192392277385786588346459932311060534204882373024773411295085796342628272136859381355796409773528073801656595232652564372442951401480866554913387534985184971358983192590667083230939589436607187381943927740448121589240168916245660720427225525937416516503857832566335948441792869336058655637552304066776361003182941300658028975918952891234153960798657146048179282708951555431814035901046168794229181242258391311998599804668435885572552725209593440539766841922772890589832703447595563640224460174453591184374006952)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [45612240267955462513535867219279049349910008501961790748894541827839042570,3464721784346960794978729954127275894386016377594048797539158905955339,10142324030199653918863712181593107,225978171361483540854559363726930715669,229721734285345357396648989,3464772798604902822624803698107425902552996902748014645189468438668318,3464762922362628336194531352640842612628676887008475059029628090197023,1822452069758609631605758141477,2337464144601003520923533878310,2773151323824055709160515970087,232513542632646774794186113817572287455280944064024399577561150543831912096831,2337507670653596706383847400512,3763488853161210035821440050241,28383324386609563040643507750035053759322824507945689902067481588779492421,304682955638128525574448198,3763492480381408787072150283335,12683470173684362596170918455065152162649198417756693321185224363910890602036955641735540537173068,13827463931362977752884127466519889262379869261,2047261022652468262642584663743435260535886,152004377914994441084034343135839829734564820493393,232513542632646774794186113818668681357563693436949756111218292101739169653870,2079934112619932664508394110658281942754415,1197922217317510908366776504816265739445362,49819812197221849326951914746087206875783923252540755185771658,3464761280073001574182508613323148001099462023596955210130424998405260,127825671869994723569877395943127298485449202677159916886330191994353377319340142449009847,422944692965551213540629348471176952888419295207411317516700886229,85080896402679373814301015759250826458,5709682307679341326540522897577921457736131821,696981374102704072153261735633763421201647,232513542632646774794186113818668681357563695302931440856097790719515463460123,285334978318753916881773852,28383216559986930896653977419705162677159287943423703666556053952010659301,7699964052499255161504354495571321227826238812066210719212,202657471238636841816395540224318648595841109651796255724461449475739658364415]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 500573737285362190603516419553210415995094291819049912252958863763603093830249352112899433885047433844662259982709845360140344127654810650385299664336030258298744121394144275465266785053307922077153045170516717159347823232826622954747622226380081847660766293396367457583994506068378422241100471379894766378619025147459546924364798788273085052751216088895660365762821183645032400829940732498535114868371182407704947439303341566366813316558109541719285291150154808595185587366726026612261782146792669494408270184932899850039611503533587885185590598687118970940637357944262909579770062006830576823878083302490074036869552470737613547761581888298573913177711133840104510853475778759948844394326198933411603662189049370775803589469458144970061537269291998056910146625779185571506144155485101470534037533068899601063102419717642540752255890090661665395020046359919408785310096840295194932813554478988570026959214039453614803635045870790750883823751915710482178600110159347870071456455587940387028452396445960505965085762770560205725848322340272820896920651086807505014370881706583289278458067539014028501834278341227885794484355132490719117217340024212694812668307610148308163031551172348669120224827419085086930882663583783668647532651684710963670809857259390473054480175944456579935322159596318722497240245449834944927811440089736456874774055472464899928748866752264184598692447668090573656168393539712049711023088609730748879743260611551324672646708143281125355102604218559456720648708728896475865746082973366589429439165262114928447386096017081001820024994898433398239795676422183100141125528064514030401785884521486102702589001299890580797806014097080962543204674294906927995312938391239538284193064542812546508971462099303888307655595211229082727517027176990001634311309298635790912234250881869528795529209919372503185582234366147818377459717400329393800062674353956446706187734127743857164423269773833692439981790968943816783736653325011447798653567379454412814198374408197444853333843651020421682914837250692036283866126053637689052295994426610294225999682512275497489664520874275550598639874671524913262243153707207309943504730712696376710259254276350846530194733108364237509047260626991212233488362442069904367498677970812162065671201748873227923226849348316759551718057989920368354648972591484031723388817992773070092740997642888928065067782504763243190260554531020177477545386874638644434461895884850726081373135357834399041347051291054573427492602252450928120630132984487185255940245879808836164236056355878829096472517484209153674683636501611780010295861117078418987203117833046403959549181051572433636338128830315292380295369918444062321182041162580367671677969057416636147860421559361401418257895454962505900827504271166121880819358641907894063874675126759787382141899542251424085717675014467674715493170098385855519872825736028572073823860645339415820441288012861242173295256)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [24738460844560161354540471218788897533672010455537907606403599673450440192,374789290035334453407753761,1047153873719831237546065698216089334247787743350378373759493423191301328218678378231147931172,233349839945800144047220262,2466209908982101217058854053415,127827493440773582070150039999010610037505414884310734253093560335251974311992397535782456,422942885160251422176569363768475691633809923282348527381218862649,147561346638076801419845163623050225210,304674839881480786274297403,3050424501049752415786249102908,3464738239794268524091671637661223758570537003572487814517081735833154,51628990840523216631389836236375660686613357933917228770928197,3464762922362628336194531486467095198771013264124668972114042118612551,2337507670653596726175056701000,3090491791108127270239056634025681553380158576178693019546513135872149494884935241,153191160533924978278227434093123690706442795472938583721356903356869480109737676116272720,90623093402726339833058907257743038218361736308308,224885735786915266647893590,3464741530803383166503755947637709804017496428393384032427572343481943,187012236982918391339373704238030456649779590982123981389856330832323074784082997446649435,13738435180456900488294293332723388990535312988,19554580322064811292203874750342758,374793864665728548914570857,2693927995832334076583849764479,232514868185836051660789913380671734764431675187560602625561174372414741817018,1260185640645902907242815131148271986925610843676157628,28383162620341314850946938063042015568312447656264915119872937392426198864,28383162620341314850946938063042015568312447666173272318998836345241347923,28383162620341314850946938063042015568312447923664800490357933524259186670,11676255688360338666115517013019680588554525828959119572804766009314054148729032523656455488523616694581186046836616878425802933206788095]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 17223776360929006687277382675966434384410412333992871153294482085489638701511350868206031683927874374712613453106075090452398374729589700490494523852007894714102813599777836019830056107994097553998992903741938433512250036176094323540516194897941667612068721784233823322513274090364411364054546141963356230791026631998513612257362188440398766359476322528813748921336741864325379324367994386284058775931772796379722154040940539584544925727061466289729682521554143249513046887048805722231565555482212391486402449653457300374984771695786590729989103312560198463499287669088861096720000977573483367195597573562039287277271103360534253803365330789909564387193117000814078812642772715442966305769503327012642231593446732129308079126271976344544435699981807833200890636697171956462037727611006733702593676349387196459391775465870980626722954044135114126927610314525479958680471653773042367555043686774005103676907671810202682534440680006104479723355525894101050731009275534145727245958465105476475266102909008854730138306416160130766250661209765542571166956031279185155408876878038261987617913209050917002797015293490332281293260875503636527944202660865305991084133397078511945346901567550871748122230263762842001719403479893103506624290779005989980901974964388750094528334139827074086835584939351821015750275947307372659227056410939365961560692700219902275915399038241077531285406300654355670912452605420151517494724488355832125666523769093296389344971329936275084299820943952086048132072403677191436308216949226955479869278745666013381008668027688713862872160747204528348715113131819216337744864424221080390007800458800170947582225344590354001335398512797669230773800551688881388345195618653052524529608041696485446857788224234546631179314272585864030975318948437157029234557700955879046907498424044289897301890032176552471394336030642317523249538412547835047738690130886597789721206379313725912054522554237963911208626851792367520994295073706610005546943591048361103427317621020761456760381769205308417054694142433192721909502238553884097079079274875418951780772744333744137864397284283136674504136955024250107803905323232393158884443225734846867255485386203671041532587419130619457447933576124464069724452315309916058175877432356090415056315051796227428513392013284462190315652197994153893988307640668213620030664788001833867018259559538613998259809959432567627504805834377426919961041752386138908484009847932819894939316847460273741969465632314688799078962221652931122146557306421358315366527219659146303850976132705054766970694841904354228196212780091239953695434250826330535371950222672284776100034928345547732529084257428878985605230378132293886347392274412788263497730725077571940885805517631185674785813147357637082670753517751933404117308507560723782668693677298642277966309918745650583221150192430595946330087219838005120042717888538127570678696741901309458946350736507375878647673021466717471368)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [422942081396897358461423785433799260382539744023311657586822228060,37635303532075701676127,377257298719253817167853593020713080246601388693688111528242871245882232350816,18700092838613888949978934825820763025688817806755198208014988955630665328848690948193,51629088884311197416724199042690426638911935822336503223429218,51629088935201780554814236831731385277717447779020816319260771,51629088899283916315769966713957626828882076287956618143082596,51629088917242848435292101772844506053299762033488717231171685,422945496140316240257396936517014229930952822774882846423534282854,422945496140325219723456697584543673370565025418658811788647475303,227303882646116099047172200,308310325320560923475388521,264786191134557596234950762,301054999191141112865400939,461828407164722774384027756,305890554174958949322238061,454574852247034997724981358,422941679662467111466288256495592390773670496237992118550145673327,1267796893239991584389442709616,422944692671219279320621503007915357986899034058651694408607869041,422941679662386294444784135456692353341128795507553737972980787314,45169180348123860853193649240039496534790953400195257272635438602526074995,10385831787685474004658636735686772,232513542632646774794186113817937305954681859010356842532627146853251866044533,30994017786378045936772819428780150,10142413177600879592720896381069431,10142413177600879592720896649570424,10142413177598518121249085675251833,83085918455395565346629861907813148795,28383189580287982001586731268377021182496742696146457966059053174469109884,28383000809649264501243422096871617121005974617190478021173761479010363517,1687995941230438491508758184188582866757758,11062389331387492655402693179588931706115893375,169105504099038150827199666033821957589654834492155197421421794630506496210139366406957185,224887063754246604967487618,1257883704913064277951489747075,4090226434055945436083524839557,15603719710692494369701663902921019306312885032614352344940768841901211188969464866951,22888972637475617259149024562408981657370395779578733873482727647486523113843363883145,37487819466751491221643,25560520339521336698775134937089525690222182344727127523764307835557512994767971231928,1911606724244071301171686975692,2079974654236152579445479666349595849337138,422941679662464125618666196912916131494563894803925496003936266547,307094018911567440793741620,11676255683620897696144177897719978458044533010623463587516348521714143201157475192760100839224298194207021163039325742875703490974591320,2268149173217337386396398954884,28383324380021317754785706065132537689419722044788055019266542133673470343,3464738239794930651966563547346557075876585665652253172414132765731208,252573928345899919296135147694067460490,37487819466751490959758,422942885184771350830423585498886174078752580538565428381570443669,37192960029470453770647,29856974723800339790458168640317857,29856974740725743986920746115443106,134469480632704211075095154180535597471338580617638,114737691909270173133510358550710334758592492153257,28383000809649264501276352653726656747874864381703831586605232607303313915,1904750941246642379113972644357628833472839068307172932461900182429494385746061820,814223031566050751293957956268875410242579395875645951]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1526138756670387619157717181730784040348027258518011840510295146564225169621386460462099936183820714791025953075522969777713095176437405515581713825333495892211428163958467520940094539072459967002125081348653117444898563111931012086829010126600330225593197472458806752153475752094331219080647545960470159434725203299152672887532122387707440169588728069124390250152015780131880504778061179053805710078205106724667867795828982376725945075419307161997950430264933649129513510898044258942207790397817363204866287386805161301721601441582446433735052442739766802486160753264616362767328603020784343597076836463788040963391726250705234175289587781212595880741701224761396526289386373534921041116194507826073886478869518195221193348890816245115441884978266990169748081302796119098539017363483943894995872532089796058023464006018314839741541519085170471438750551076639278008207650855682861351814463514955437677057793436332168638788905722816338450426758273495279449348348591075664085181673459924765001841650257025076027227226371944609214644926754150357730906368242744127645925675206463546362171519081160407310887801373812179454026137529169216358901462344465708079929505739289354310837162724704079914438180422153764612221429419071824862915587397508777919459527248128875126184490175944598983235867807061935814688925143275409989522001167366598904593061548514360169158819786351586021099827378815248755727839351329736749327655625414965964340253737472476193930517919895702901761042812279464776723003807805599861287916061203871939716499520438190276730069170811451720188751911680701355437206524522336973531112178858616856186165422807681975846731609070240807688970247672589592135609748992500097518974301584567263772171316685040960897253471602255300025221247562634556551923752095458397608697237936245878002180342769728667956985706887838218478655270334860662636284366667276363180517483374483142188416636808003938108974287262355134759758852640282581172370547019185678343690796763274851081138511696387605665864628608015846317285022321169758598878263163225108638449743161093281800187868272480212759388088546174378894264543271786647255074136290076131154173005618103178347254875768770817832726571691300563391049063091779628856575229950571369586440224883549153429247421011179379365700792930402942564170275659678237769983123125530747439247347189985325932251830643223871904059090687549177499419086132263494139344329624209633143406729111006410521267568915109465734657488907780257294821746791335257737407451016591534976316839316768855674416168852024098892853177988406508075078098289588820177630801473054265728369643235230296324437115852847204901548191415427349575531183110640404816927725202815968034473706375557792183824394679443538974851881047553403658045758735242620371653824971306454508257884560587012247700582617337290328462183335409314303266721545674155552146850179452597460425096703480754215138813873700894637255008754277978345117508551098452608959368879345608293752640523679524884121956677312954204490543444815602692654548)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3773396000990839734438347647508,85080896402679373814427116549086620220,28383216561632435846314995472591312068939579455603603630102531772836620861,2047303561842684755108614097231221586864706,232514978762108318624850363932349986121713687661909490960398347847936863775304,308312391463996776758848073,34156845569445014835367112732191307,37488251812315718527566,1267801731894731082500184091219,19797890041791689715745013824105077,307094019379952797156551291,422939670229692228157465944494703851997162195683948412747352648360,51628990804602063523045177219362234824655501432408517006207841,422945697007496941189543754848507027998395418980047668870701656951,422943085733175020330345999160106973609166320400182771832344292216,3464721778521638733065961061923889070407494180349711740054303006796792,28383324380021317754785706065132537686096489479121771135277376532311714814,124962523449852433004707393863696591871]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 627731175272798410652217877729201051039744300779132689064509220372267010282787540905492913411891696204879066130867482278257236179338884834471535349836198883365196482883519387107859240378469338380819516035611973804257964214082726256700820334336897128614753966219657849488309243936329676410563937116173984958475759588852163667133989321455042825951779228770717334435423595042696761659761128220962786531736983362197145088422686684415286411059034121730549267576860016930800551513668212427821293912576249603028164342509041663335304116736849308627981121795520214491818092857642150211038634442810556687593284617118270952908561964666037695623916140307069337921807437588796191671826700972652606940180250637489539059371697091385627243897754251942719511455038888563097488737075046116941171805246723510090496360051603657615177999544157502425878410633871693520852233309895489062606922632957822309972516539084582643828970347014106140449120529058850683892572358168922891070548450275570468429713879692327043465349861633075811065576311034920749178998784641633675392059241932277687424267839284815956621994385688564638890828144089144581498381665966254529458233656011127108049073371849143075021228186213937250513238472693337854925556196840574367798126329252632020650847717742287328186655236927589014467600113070287009516889319472252289737503360855256775614301473689647650754020531424827275483584741226221881721638038565066773168067194774840675860383595901581659882701686596843384301678860265748734525126927833833167927074904956674891007415167372081707908161315460870520171171036225163006947272026566350113106999873261745811793693734527807540931148618922173196769400916630143193511832309995067171879226223016984485869741947801148226566965424818437374689570226769225685289895455432196951449826738945309030767126814660485339890597227507876485177916073246112088426681075133231863867701613359994731854626706096654668994876924649840431341171779406526621547649289459332997229162942019456022558322013238962855066918952119268355352513531602658452980172634533520153222331163254281826056745475962772018391400976994100492384808572931349913926031357079407479043041802777017812613744149799214367526072939876041040087927515751071291029806979018588691214045652424144418727904745821914136961513554352737436536367115649136826524422542671531446124061301539738973010654207210092966043312003272667752806741646216904693788788697756967769240904925730507266843095285456953531642278434656648347809430488375019953070803872066153312338073636493873925290149949307181195809487851541032104326382831870813168138730527774077090885217274905967378768798750497083596666894596530459224559605506624837455654105816695314765803617518683553724247712136841128266567893469795775856401522200617431142704726840261216514767654930823720154529354528119089474585198575225520)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51628377713585477070003167052576153808247338340312537422376003,232513542632646774794186113813187113461039925330465445857165207319611424582724,696982703330828668123036808334367241251910,760344773928892582808813159723569040482080144594250831,183030554940887272532126030555979395755221875191580796817572149476468438082693771216301148,422939670229692228157465944494703851997163404609750012978017872998,422944491803963746946837098376937772126443531312299051697338330568,3464769504381519680045903412390848038699254143528919730233731869584843,28383391779893409831955211380654260247307940138654046878120151148678884813,422945295591852716420668163792118729783317626931807398433536749006,232516635369977509330089441434877100755603171719094157761254414282440190471679]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 593815833513414475778565262021852700756054323006103588235464271116825666688996089423373892340740322262453825891692597240903433340360171626080390453403751346606738953440047017147506856858156562330468325945819368191956922224796777778434446501658329667353301215825697814913618333897396544376209623567209375270438418069481316902317600312443693033702121255128198191367192928945806328063489825679306453577694988449648201338267429703115106909196914545737543557798955972994572213587472325248132226737034993409234324982884762973274761601444471730551336992709345433081178894963898426930073560242424637728489629979246801949052216934111477037241606731011396775517286270243714182429309444369244863615325798447910747706580099739451228670525133131312489082329500878847478650383098936992977270959430937578382728461444692669897807638355942983673274589018555975272894341334822740674372923405640441095646298162016398321396560861238586358206270926244681059932359387339789445260727423724995845368422137906944426894280617316138562942135063756192969338103010664406348772921068316812473581092040505058988009377466132058964426473876128103264840622646128890431153066460399872768131005758100364512015271081238406741621126907342750407829780462384153290345495589260341873044024164509386577604624504881771133901316430406419445566378803930447622110692017391467502359175186682593834438879996160183534961820372538150154004018680967059219011314814197842859852875351394620539677112190333117455655359923352835455098740729461598752504017057637683752720274558552470722635711437902444098163766471279255841046415261760677905440278045343697845282137758255764349213628753353811397353345243776282540174222112195863650652883082097973804070721748043019120566504720257578772576180519226645386176950196305723760172724164905423083498857407734587152664709456853781113963857043065773815148139399133494862754234221362387697236327580914315043662798042973793030275886019434797786700185072029170395806896017551403347936762425221098467434934345561015947528260896790308965697189583698329354924179487185918085004338539969088660384301309046619589693219644112042405252812428557938696143719642964844560152744782265116158237598361035869922632998118534903958437506157272109243911633117263597117269096156303259786965941689363220819320720104920278688960314359689283910460361113796842394930791422225406220962333812388571493634444072463323721272925637040613757651936888365202866487868231336075090679949365042622982226511751643952104151312955776373775579109384391335399712039839843117317034739606104197861332715172742854800954247655654660696439679067706283574139277687720000547312237186657509664193043992546863894496638413504706210680412696985182594132109342186762391954050892034853661067550406371839247077035392734047806986264698287330768455837885927109891604118220309088)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [265991427100954327108988428,6302292201365414681396870978097675025420601363769257635663,3723878398533872721526152507217,6302331123713072036151403001919277758396153308612392267602,3464748115433646906002830012412317396737698018075955403347497728749395,336095397918854265183121248,232516304018739832679182894958217171290163977075378274040777993939346670366566,298640689669089370341257072,299841055298357802517049202,1372178030095919432084833139194510875668346,696982703574227486887171208517129172660091,422943688457634058768057253398282920445727526280919941619140407164,2456293086350975039905994551166,270824768637654675441987458,3070244840157410102094338928515,85080734054267234994841383487504134027,2109692848188682590625582428045,2139382855178826843498389614480,299840464858430055638314902,270826244305052601908146071,51628990804592197182693053901781850498651721555427880785555357,307103759801312864211087293,9367552643326951825196792525021937907974412113009720930239,232513542632650066607137652137941168468186540920393676664000686853085616943046,2416739461273719729719708135367,3783299521305122776650426036175,304685908162022014688341969,299846663108639773104451539,307103759801255671084265428,1104541561563000100793059547007528528434988252383293399,696978714916545803743623462352656141955033,6302292201365414681396870653480083739505142209100664549341,51628377713585477069943270044270407399186114941245605567541214,256314706512429849740226527,299840464822401258619285473,10142403264407387126738050029957090,232516966384176358323187890204433070838045069462989013524427970706831889018855,550802340579949393653063058530078807986977064938450925,577740738759210812852592736577330068018700266103189496,37488324078818039476217,3723877189607710771740029988858,10142403245062212829662548412051451,85080734143383199721626390246577942525,20122418503806724371916642843373567]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 46087500731745866635384780578655723477865016590197887445553677232120493678444274333682834684384339345211092289304455986347502981708682595148005702047135882263960340988847747672988626732471330873635025868331327626858328597565951450942530570381092299799295968624382335520421949028866313108959958177053001752927263311222862408071269721542370238283549842018970248255038389675961523262224280268274556707958350203181878651242862512205674303684775896470971146982670493970545690698154245373755330006678195279112591602899991433172619725162885748226301885552317360112941976698498608757289120503498975958894333758627134363838589769533405250272832682692018062530820554831848094080086635968609714575705195130398512280123373665488435609041742951504543571070854244287055709654109108489250799250612752023657740099751509351377505885819863689897018431741068534930768448704071442301721781598240865620389180718053045183533796261601308235586676059711190424999452234164504950086126497692188880197030838010562432855043308613000788713547140843392935158950328352764822783125235650106665164081079969974324798204530257707741580485341624299891036219648593037187774506004753897581048364297431327106519541152946460085573261484417545975095841606086252836608084824208482226862263403432279857299723451632491415340820876703284583908318644040124001692635902012415322819325702061502267810163112621979014635854271419695635688288811001714558576244411052284985611011890655488143200468549059558945738009534021007603479982230915046806374901178426562665653072425224779204840815476018125790670861999027380158551638376558494271380204904108017040032605273782532451560840186105172399929805272341394194905897243073331537287377662078217837945706282384966287180325464348833957264079658139818980877413107408825514051105156159505994500769707694997024774998883367267408742616594530914043809359803061404743581786399826136041135925646810554982752415333630996216851769835569674079352265919955944879783466195199023410606243486938141401829629191931524786465437518966481310121058682273611587521414715884253997975035727775490303212784822449394650364972318426136102035899150322636142314738210727710088452324541498579607868148165114032760242045083258077707900037896714108079288903411596913402335355614778480059778980407739752119568140578669656002373598824138134337847919797633561706618659549200972785753044112619465011755409457035588928013086234773537611483137244357797621654886200914668710560413711386072546144622000507206025510160513048176915548966621615402157223957417063092801573934556924688213169723824171052773555537343927049915923818697955501545470532379200798092610872628679829994835986139568639490825859626824245565258082184017583029251513517921975330453973121685267931280984613615151551209168689953449190673368080881260959589552930124212293507476063078780220587003606545644730946165442549337374614056076331248306082814876590058697933409498672989227119193821833017006340113956136466733054401393063241554045740546851358651405417377478839484249328163333307312461477944066547387326)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1350402616338675437877422097699664854396929,2466271569954772120498770587663,127825671869992914097627178134369251473279808340138994619304097883866641576170074460663833,377257298719253817167853602004564938379226003689654612986789189336255842725921,23204007592447390921342438517289000,1904750941246642379114575540495076675904960715470888157763654077758562171817340973,31584104822205691113518,469074434423568045751545906,232513542632650066607137652137941302327106234287159955729977977785505113452597,85080734143412216007620734373381943353,17083372730348448375021613381320270106566733888,20852822896542975549090824159899713,22717259503954093588206726867988546,25317308752757778597798351945938383285290259181303027193300021174596874386949303119939,658865096222845454934085231954108244078661,1257898209957062497617536921670,85080409565408418376039506800398020681,122302931494772646875786386323584823371,2337507670653596796545680420963,3763488853013203726672420581686,422945897874752473563328197593103956645828275728674177830960247176,422939670229692228157465939050185981262141944566568129139022016934,1904750941246642379116182552135050820047187277019958059338738037292225650215891455]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 569029797528190195721269423310255532485536456252153959384508807803713238649565672064580667656456046834071374521206254407884431469243287623412670599896349962888601506044210544881770862866024717199296576614957938435728219337184189074830242148687046424765639285436474886557806537938584464317927587346193846351934018197466138572992481677450849156808681128031709065703404007534101105272543077585302443867201462699757067716057143562533578561182577012367265625133857720595209347949291980174564124610402069610578389569785486621957543443654909275337700663495610190705866567174448128211645149147505289932036146017855296806734987272266566527721839323602197299884606566400701381697052832326747886233495178611527766973751553384832111174605005570154746537630129798467812147703148200714899054811623551276701202859166923800634881004648526736734085601703966531736635366030097049206109768874993133470021154591857433707281595499807678729933730390263548254506683073200365424205332046443747281787971830471606613407268086251699007402124927546489445020135055751995833748921841016383488442395170638372941265746642562437842004612115045339771777217386836715380975148314266461394220472765428524809920547092214138853075120057815856614421340775599503572180804266843046044719502960746634599546350282736052034035428354401561003896331485353300819440811757560421167596584426150790202620895659024098851237868923410439381155519895411834914370546486894434780170930428580310801463346694361833687872251221421181088732643906205421349861071091008370239295369514552721175075673958032107612269701935255915004062094738736667405961030023110069377132603695468161390543473156312184104571776462955133399308903472524058487158599425451193118938029501786895106036402661938340481476358179721742007929225803176371313252201733038619814570994268953112923579416486116432733611099287571106617765000211104845890677903497769314663840560101331764568440350679669493273887101020579954155031942293182082558027658930047280554661001850218027559340306866914285518141104584402479013251560666720059453288241880685382064982724923547695923051042521451183990250546996960202689063767026994161460222063374877024208766528874709054542401345532768988542205990090953971217956563898662880887554896665390435200584939335970263684577105752676329480895895664443062372205276321500695973191168575732991647804423903873226935750303419065843176387669000430989781997677028199807855884384654782763818398765675153825330006319020445107960333355915422084450078233281546191545092891499099699636528055280484612791523905015956201796752994176228855357496239973655421424371781381643552956532159232038001495891040288025463987414413583880662661849982877453978485480754905561091356760811904480228735157843176553233706593655323717712208242491702249271470187002834075001846230304935441617308941263827374659437272128677359920505230137329479246493988478526505740910858840748543763910355337509412969150287705)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [769322778486989096850203966915043235652825395638842047,2416735833167969238120587768513,379621450331966111025312453,85080409565408413800796561580231373512,37488323869908682715851,6302379016025868690889888514887400781285060423048660005580,3464721778521638739053002786875208811376479345001948609964542111527629,769322778486989096850203937192393034607552506312798926,769322778486989096850203937192393034607552506312798927,10304702135973716342882254030091032,769322778486989096850203937192393034607552506312799036,3050435389646270299072333755197,769322778486989096850203937189968688633525599348175678,3723878398533530386368936194879,6302379018583496556218968621743849238538555707446541956047,6302379014197608959909667254993111719939400600727743378384,2693923160129055651053305279441,6302292201365414681396870653460233177547466314819197744082,51628696580425455183478226025567097025799365542635466246075347,3464741530803383166503755947659489869342430175892953035360374082515924,3464741530803383166503755947659489869342430167427963540863945360552917,3464721778521687784896621201826055296301097366882412432540087623103446,6302292201365414681396870653539512121440020870333163910103,6302307178469130871369431707476223727096301360904588768216,6302292201365414681396871302616226264224801486590811845593,6302292201365414681396871302675661894991222546412183237594,51628696565448350932032254416226998902863007594254619156689883,51628696598386215027475342257265410234615241002579872477098972,6302379014198144215908715703453416383095346010741517071325,6302379014197608976245879485557957864200827574432208008158,769322778487005433062434502036112951069325412627919839,769322778486989096850204016432644807068036391603811296,6302292205750231825601760440276024083188095582321448858593,6302292201365414681396870653460257359015950148745542513634,51628377713585477070003168381966507912453844722103812336399331,51628647525591043223588786949446668468177658106087248607065060,6302292201365414681396870653460262195899820227979652641765,6302379018218121146886242892192928030359484952532558820326,51628647525591043223588786949122130100225047895531919152264167,51628377713585477070003169711032125517835092987227626789155816,232513542632646774794455868962320579165446511982295702616866715076659299628009,12583345781375569936058653027457618841247775149148209620019418985840477613381724624997824322319338,422939670891787175782638912010200703966227311430023929355239175147,5500252059768960210340228543674713310690551745394602592388643279877100,646734919404947560043972891909431894609104960809284120004352160749,640152901175662735875353015179202492589174017346749800550957724654,666480974092802032549832522100120100668897791196887078364535469039,673062992322086856718452398830349502688828734659421397817929905136,51628377713585477070003164393146547141813825575914228044542961,3464741530804069739471840632136480291216326201421952351763861576365042,232513542632646774794455868962321114486795063354505140490887929992916948497395,28383351363013687201518496346858391604450759758411631304106172983427740660,232513542632646774794455868962320579187227241921266948191525629735209797825525,232513542632646774794455868962320579187235218262896384093054496700171210208246,3464771152497572095330197907723401749653855434199639394902962039174135,422939670229698215929763330300367445474794590249450366747461039096,422942081396897359192353020954527003974310086295809616675511481337,28383162636802587480737963773662436079111852842303807497817735395038999546,28383000809649264501276351191689523826562823316269479155341484083342619643,51629088884317043423273522654363201749647939742164916301476860,422941880652334267038488016772728409952067440359647268597778363390,3464741533013683110114644752907398103149924762168506693920668721099775]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2884379541050941209119604049133535804320770156766359985533926219174814242412423538311362666644733141293581185778220714958574189921826964976518540227594650202021221788330263828953115122683696740291309619081830852936027398146136275521852257500396569579512240385690082449915051555812688717460508774971688125105704122751229568998007254525039784261943763458148050172639478959786781656496156548157815352402369678055862315314281492790338949942423067734249560171982668544681496340467174784384502355611334887541537516036909042041675792277731818714321161502678263511883445141426433817487453280972369261476758035325479519560176106397727904364881566153428573979784799646511073308682581663247723086818806019018216331684566582944100640943198928224221013143034310055093612510121807611908519371860943782520913222461694071207452267523029814377395889810104604818518202347347667284419238076761178750109173844030841951353142118606997514714712637252740252150154255664782013223911725085245813638795882329620948434252826630481688212576562711694763514218171114645906970040472366645530378794800574348983496031056523964018559452990033838676776978764440914016766600717315940128995919658998211040637908407470105847981322284086581226270633567894386668148712524492305374310402542913204196033146120093197462300491445367878973660368912908187207369835634237934443413958118385197482775669541158198995278389541783408689044185731885939873541561684724418307231139024329496417903297695690024005779733159012161812734437906803469351461070504509854368118214018799033921118905139078480198613664465834767673971406944882153474505367614924465620544561837063414369337453784035655668189627247971752453458966768010881074680966040838931304475504201455409094777896715089860225109278770189630788735620313795133989874907227182949374944770425490972565613486944824509722370922604923565495648647752372243456939767524882387349877324469725642611248694520111812982228616365359200994995949963627461114318786276229709815536577052323977248461552128735398284965384583768875457195606193208072065446031822249669825617184906760046531781863982285481199055779310181397700911166015777414691930180088871418723001080530306456667459540690010156950400011085301397365348897036604119858199048506391620119611743283575749899995951402508608304531894715690788476995849357771554430959504127471570478551111778138907532713673900570092730404913934335877259761072753965695634297352166090902403225085386970631206190170520937992192693506009267570331218517122406272504790711993579412980899305337237252931878651666173556081726020485631675237451209141185245117889875789871783356778522872076285944080691379595370727707725909284590945905873216692245288197150469990760613400196897513212454049750517458629894966494287970909509247113500008281677061498593458438754705707915632664472695306097395615202746698418165656201220107958209178792278882073414207884225484223871910521852894235636646025059918021448338850652780720983390275422144415565608465518836272000883730131577950694820991789721465616502990457128855240592535715692883317623869)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [370025925411830668109362374578423220573119003021085254579107578873217169306625,51628672045519697077810520682512255703485875211636448949449730,422939670229704202240469837678720407767869396439846782626509894659,3464741531808479657744731281566064622669090362045512664425012667888644,3723878398533818651929459995771,28383000809649264501276351191689523823907044860269738081339412431218291836,1536052951828072501960284793390822612457003802386256057131275433536343212601026262750909674621,671417487764765650676297429647792152183905242357631446091277022334,46051916347565163228497757073951143116301035807711228855369709969527288960,28383000809649264501276351191689589170751350507141740782579038038716068993,671417487764765650676297429647792152302760787707568882138242888834,28383000809649264501276351191689523826565825410007309511005978504571532419,15603719710692494369719766864194216820877852687803697146957883714295886695964814226565,28383000809649264501276351191689567387362062959823264698444264772605752455,28383000809649264501276351191689523826566799104357468466139186934471472264,3464721778521638733065960838829295553070233187182817039928085103555722,1904750941246642379116182478539335300626643816474574308508811834044285924181324940,15603719710692494369719766864194192871615361921414643923168276328763259872645870662798,20642761730839618020898398942478427717645091618267132460610211148969651189993418962066,28383000809649264501276351191689605508293620294762175574809026864436491412,3464721778521638733065960838829295553070233206525630153762151898854550,28383000809649264501276351191689523826566799173686947845300596328870720663,3090491791108127270239056903780825206036382395081987440764659285568644096841266329,28383000809649264501276351191689523823907044860269738376559388404386706589,51628377770457986588105445762109215030745774005182207985202387,28383000809649264501276351191689523823904367324699646966793997795243209940,10347442147229002125022941628547158383532959331668287913216795662070424992734853018803602525926614,22828264234593563225682793587654886488714282428356028088295209963770755481317438272731,6302292201365637710628256670726575052151634611793277891804,422945697007496941189543754845847598124308545259550411689204921566,232513542632646774794455868962320579187217935783605532054737060460208310072544,4576211425201861859,18421798565158431819317093642528166484890039528,92084595040054586729189921534781527564351666402541,167500902350179098157818234926008022258,6302310171625420832587507905968319570737920654318681601267,6302310171625420832587507905968319570737668452739548853492,6302310171625420832587507905968319571623544513841834898677,26861197825991664907518,422942282386845333612933948926880142997324110477583915558815151360,51628377713585477070003165058734209648478051878864736495088897,276876482852898336198145282,276876482906941517497283843,280504588657459513487668484,3070233959382329738054484145413,28383000809649264501276353750075919421291326552528003509188511888170300678,80427462463830570632266332394844894471,164842852383184686497463024529152029960,6302379021871875240213500187702140112150192501672390178057,3763492480380958365525487564042,301058541290275639657805079,422942884865952415223253629180143114852789671701858325725078369561,2080014540567569833150925644613477519570239,422944692965566190644345538448390304820276790439563802766386410861,165506330457177641579229992759609931122,15254214270175963456093280316831093,10304662544862787635142154567595383,6302292201365593109137860501926120372500498064260732302793,51628377713585477070003164393552234949175566196650702252815871]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 382210555437285837543112054373754879482990105752242175138906859557957755639700904099944038299920817198677040806293942465479371857016988451167926317407991581235198184645757708097852257906370765449096926672026493434308941184770487337049241643412803819523068066512025471634739393017885225225816958595113100466148019720148876206971246786753330247206536944681027929539902985275355867097038348103427177560966721317193739277137530066071413301844878523789562910045680276758657241771803551797794712569504435294942500100985678253343488731288719139793983708782545398515939866787085770149726785784071138867431424212810888997054745434384271682648039806202995314091980095588938252599902097762245855384377253428826279874097329438595479776134517466074831545707412740189020860186504020039355535445929327245064964057611012554490493163689397357725828719215529997999237823659341342134353299991389047272303718751923998034581383106322820164493950095352181113106266377434049955758125896361118772411495896793636692025119275918677538738434437787109380180481995342473753530211877582044845295968690397789646993790161043385189761128620967752375515950835502964271485082112998052378191938135439298139767510975311996000725516808726007438343703980174912316919154286111958750212796905622906959831509987021846049705280479735601932922607625107720610800591069439567756652242966259102428038157445208888238769911080942045889703019865054621631282320708003998212977454198295548196020830156072379158402833914601165779343376256699937159856944492533579765948190821107506858408108896422822446303841042574226316118304255989014038377945978476936472868821557770330677892624018160797624109346270888135320183863643806115498560235158527113316511284155856699553542169979875308926916153460435100851583726544909236333643577731412376601755130952896983694470509205661257006076943551492576514184750847185582504410847453093430798663936157931025353096152226643437335825929749431950536611908975947895387652081000950163123465548545112665267316721123047542582433236069107135627741747203966985456653627387638823339629751572433401179857280966209478338981655968382642152479228104761392142910686973398451770246763620236417266459163717902796508520303531308851257554548185544500617483079815993578064631906541469124563454527101117075785719699011224002330481855190195483883801093058122190460579666568473202146760144574095152071119697260347493200784759385200577159068234317173219942016690625425850919668288070567563241872665915899541256453910406537065699462318942051865186838212812377914803359404027886423981096186618867731535443067724234732522621885133746270514000897294513678240934636766018225757561082330175294382689500226186985951592399112233219892916151129000771425904054840382464668882467978672495316190367624132736073615955761022500553530363711995028686449203193161578005464127725018072799949610014626485393980643093048089075199431922211231367915401037046773190165184124689138764009628977288052706584977855410846660801660756123384715809084114189297937744018561129834222960656439517533294615791876106846399950918713948810414929390443643137049652462312497879640519919586839043081450428390444881906875721501438)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28383000809649264501276351191689523823907044860269738081339390438569817601,3464762922362628342182303962258863115223513496654561965568990706415113,422939670720111754783614033416932647941326101473273416201079633424,51628524925955447460556864765692582876717088688544277551396372,189993080028249189797725738558949755156152331077941613125554589786308959169189105110365720,422945697718667662525073331675607355415812631838226015067133195801,3050435381382128947448821462558,51628623005671524557487092191065509313623302752054645282321951,304682366927719370751424033,27452034149688306284068,51629088914249694330918257997791720721108094785875062679680550,6302379014198724035283877499655096311770434868140672562743,3109815400085126236027799713336,422939670891751256091522821076454282423450993445231574557966743100,276875449727126210991502909,253228319048638126180440218127293560386,1904773562742372600634897133541021496379747430290762147464293646827816321740453448,769324241371310744345734171604585829046436912359159369,769322779825169929020050584475299914112953418689951306,37488324131594597611083,143573987278232572819075323381236414032,422942081519589792104541265411490055347553235903897577679895148113,33507709397909322960942432741176916,422939670229698215929763330296379031261262107919511230480108500568,28383162633512583462580806353979896910397191680912955016211007436389365347,422939670720111754783614033416932647941330937619273732486807696997,276876482798848541182441065,51628377713585477070003164393552234957640555691147130974778986,15603905025986841479699661106141654832688572664265418807392520943966543577606601848430,422945697007496941189543754845847598124304919072621565341009720944,1904755467798758377169948036880195242217454232511254148204913969047802209721661049,232516855996682959407832746861491651273304100169422912566048001993246667716218,232516303856975216162116673046193218617468986270483481564143122134855650129537,3464762922363118755721157902175856156592151125657643013151484103898770,3464721778521687784896621201826054631281381937153518079809898826446550,422945697007496941189543754845847598124295245894096333528642631506,1904778086091606417363612525982021670959575552640530248540148634822364845870921561,10385792183277394244725372342646618,2297896008576269410524477962076,3464748112822102864866778418239335998927211119393500765328306645251933,68697714047903646891481162340115259156244784035680,422939670597512111514342864852586457184550852931240490138493925220,3070162632316232565382242416485,28383000809649264501276351191689523806624403359683863401558053989136873318,224883521871146326923392872,10347234353145867193551364678811368971273068843321140767011591339385949524413952267346862046099306,51628623005672621085128503941805378624890768871989894339377004,51628377713585477070003164393146537212901788355456012714260333,10304702158945668765400359257487215,34805823226624287072301441459664752,51628377713585477070003164393146537199594749740401325845002097,422944692671219279320621541119539885165078226294303181037653735284,139587412920971526744002568364074438639161967622008,301056327482821818400782203,1904769037736503895523010983417204490730868919864263721812245165173591710653954047]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6814091097646869982830345976202045829138868978776623234351815374818984366482725707871367050153748149907904859781781084384262728178257298516758983700213442993774369872718018066319820474053975403750594376879759869494442856286711913307452478497635736880078943164434134362091494808600900960277141468890260482744769730455575111478794448540153684628859946461911454003402547798316551129787726704690416079167453985918761081009637826717987846048451480173113712647474939658616828750166722381846268776994270889785231289777446628554566993835341099327003867089764712700150842185912211241770384189106573976242916173360390059030360502184485294474821432709025016412275019869152376276845444721344757238505562951766952792203542390756585027785408987705120487841265490192551397021818893584834920828350126457151259273640489728093591882064932370527132214016708499831317869430135956379186390908096916753057074129153258631570406912020507093298797705423012067852634547635667881306091553547181637460268547465375346985655491817140780995350677968099069648613450528609168370550043471823254912263138323988404976777129186002202049143268030668800609254616032318218468330833409939271094333883505652556001384237356050328573845217118129363702100129722056231910187681430890511755735220337410658818441337819340082031191935865807859787659606148610927865055772372604342293523902679761453773301324777679978140702104061408132764683306382869656674001907287173117302501047246850573732351783718475022171028921394944155308930037052688661329408724756776807584230201280697528015510624880612535825384057981735282191392739042110977530230753011199056004025926949103812141806966881657987825646355627242369596202160837701901783499547747306887897605521931561956088189688792185746553027168645188391849353572293677216296893281656005723377312006185652164578815621022128449757671698880786763804092892852634820595004157262422097760888737824466227110887962680449353261297824148047097275699900753717787563518914665457470767260279237140456753183777341193216648669433881283809138737652082322139120514472680712417585303602795562078786676088248778028740998460157479053109508576616999151290862733949350692055004823184981383382925775510105979702908526812615095232089020314637873231136395154780970343779040798151029877378289434782361667371156066129791424531911881067560519667036952560837539601460119135645136609532751254395487489324761498632393525677829308303111404323073758974346413528743063417201268331076418144961620436509654767209492656957714262157099598704861575018834999833204552472095059860565612984329861805343786008628393881870928811133307378315821776809573415780863681316196168950364126825396822390833989253661306988558090823104141869945993793426668049864874165326335627184515123390941945725857585425882520865945925792425980069986167641838839746922095654737606314940551796481241105311588780396999800287720270659395453130812309715971329126499372149160809707018292860783889413804779072879945483495642983550561379590874149356902258845238196620785629522862595363513502505506417090062489706447622524855402705185901415221653354720955126266)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6302292201365414681396870653460271866125785524295638988802,3464754695844938206439884922315702668916451698487267151011728571250694,34346554543408367045008411131529307948943954990910253257814068885963683847,51628377773451141941359134938590411125650158276642101689333770,28383337868228401173284611857028329750119651866201979743618636448902953027,3464721778521638733065961106503594085069207766645994607937073213028619,310731423965091317998467340,304684285785520988621420813,769322779200710956488963923750298622558599634983729422,37192905966481296636177,18824146190955681938067248637065496,422939670229698215929763330296379274650183398139541822069114419484,1047147903958981950478289552600914559011037709665827540254173184281971588067347716517805570333,51629064364378158745358260419351146761510272463231960296143134,372367600248352166950615401,422939670229704202971399084088484785265596648757226444333914536298,422939670229692228157465960828257869850424697756347743620874647958,51629113479075677235065483977132952353295024912814943203768761,51629113404235466453801727886456005663050050243650522925251053,1904750941246642379116182478539335666180502677563229320366176280752344964652644855,28383405299359655638987012594670380219212680913843779311037616196021959167]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 39956861065541980148620923325822123619666230217863738131356955279476155290923572581516169641161069620368799156770891892374044766875253084365689907572396528660576250306079814647753992596257478125058870174735424074494567117285834486801753130121797675548680979430447469358470627790574573680112243652136602025277749802911190888563062871028878040119106641151311747809829094568816197443883771749766559052468240725232754123895544555810906192175483897060356814844448315232223977952976553072212666635304233053419105836534942153623793699354307304187518614067956639430941329773984102463744639486773569314732135048263471083200168544050428977038091428989034169827819460789004130102578627774465936322375039742717472086900986096108845849464442576583424178223097514568851818185467927861202807345628239599529350842206683237520033002653454100699077405042214927423970248013437112182047544344385360550436432803089808475276374022049787890892308857458821457361781821968125845147830481621669631071113744948320616177217487063152608764711900065553299968417742151970907878288365467432206861479185210402272665307944147568170491299078266727094377844160219577142894623280227373526963250935705623733982869902808231152366850590859905242027638744238235956503708185478458436341850476942000642918550553107470515202227995325785576514226528421579451926291819752743165682674760844970492307499300524809273262428370924102547891801097558504945532213374846093136775759024500907605153176877949961232792214876408900962461449818773508440126489234648380931810863466202693137190075062137302844631791829920223139388908506483484127320338997445583783870561479723967109547856734766022212672451619518590720097070755877492274932228543979283590433509833372004814359072823104368986676792071857560369701145373954915504921906345056069234197081474033406206505424268156622134499482973247171263043650671540633530746532049966487080838120894325743835075112383287731732352240413791817274965260568523860949427239876180798911175849139585578642186503272339035749548801794125444141408275392308703754981861280738355593687613967409894518731860289002197698105111877403833173683519072083313450360399911514446237558432669570951984513923611987670766946492794126730060598664015376526091824461003339658468269481207376536696457894363895904535460489640644461438638770870802463271845493346955426969307552329962373320129847325766214395050658558953750816730279651069177465354727365507163264719932482710048378836150023371239852420012729263997082526319691907012289851825038311895171316695727070912524441363015178052163223052781761450245595743268447817997943602458171063810476173455961254252863163328739834657808519229612670886852709650168785193286677150389978872826092774363330365675829870234587821009597492329031483645338091784428635343710686993375474504982425282787107001710439542268454289611276054650488654779704596834)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [422939670891751256091522821076454282423457038074329647703840274969,430395450176852902573914653,232513542632646774794455868962320579165456482895798320844201694147986736691750,15603719710692494369719766864194192871615852559593730274580718203498545796866187541031,422939670867231326706739363819333962547763034589554723450283899435,6302292201365414681396871059227311020109608494044443589174,6302292201365414681396870653460260987269148518529830763064,3464721783945839303084609001305626090002711689291902946612886856022585,15603927238162675527274329165591893254193027356081488059522604016685310174394917599802,422939670229692228157465922708656432739086236126013430925699562044,3464721781534819217525497239537784614994160624653122940755730154928702,422939670720135702584246345117359912339243071812097889219665738305,28383068260527979823707656728310777816092105491752514420638353314010118727,3464721783945226289901754950258313482018647871734591149158258722486857,422945496140322226568103443895366867586626889292990083163430861400,51628377713587304125466685957670707136645375550996711065533017,51628377713587304125466685957508428052775533621520734669257306,51628377794403229414134959173958387358988297558876533382462043,422944692671279144985492897090085329009279205384842610149766216285,422940675326168503721498233053372910643415757056823728138186144350,422945295272985876441974869355324513091153069656863302320139811423,30911660040112826115123107255892580,51628377713585477070003164393714494224797329479953547852528229,206902070066181935631008734995941663719567109409631250423667447781020968874705429432810089,42186938393362447507534293791076008862263557475777933966964673987258628715,51629039844459004964011389735799231097339625253178762274814574,51629039844449505114165758072708414579784096322957552689363568,51628941764734889697278823138498676959996344723653732938824305,51628377713587304125466685957995225690301293520585842587089523,6302379014197608959909667254993111721857934041987574676084,51628377803382695696925258090311539108813825403401419525208693,6302367041576195945152961330406962110067437020588182616694,28383351376178125124868010291086082941968847847477819241372699156983069304,51628377713587304125466685957914096051886834412842643258358393,310731128745075742011341434,51628377713585477070003164393146150901857087326884620148161149,51628377713585477070003164393146289611588368602059217449532030,51628377713585477070003164393146150892184795164107063843076736,51628377713585477070003164393146150901857087362926611306658433,51628377713585477070003164393146289611588368674116811487459971,51628377713585477070003164393146289611593386837023206826850948,51628377713585477070003164393146150889766058081162265287441029,51628377713585477070003164393146150942959679587921491328023174,51628377713585477070003164393146150942959679587921491328285319,31585856004692141530034508786618497757989189672202127041950572112679221896,51628377713585477070003164393146150940541827948692231368194697,51628377713585477070003164393146150942965878540635577938885258,42186938393362447507534293791076008862263557475777933524116715428663016076,510158041147287458545110449757171802834259705534384147548804528781,4179214673078578860401544804410751408331477682086033435047155303496334,628634369274414293580268230901301039193016694058107913074457721487,28383000809649264501276351191689605504304962593293754277237423736991038097,5149772753096001893009557347543458113069192757724905611756475950316178,232513542632646774794455868962321203689775856503243934144142069585484121160339,42186938393362447507534293791076008862928577042630675645101874981356452500,28383000809649264501276351191689600059787091927645297894238196117798140565,5149772753096001893009557347543458113069272005235840872184138031184534,3666975686402716704302871517757378424883176367161144904217806267366039,34236126601859718024409455037732875535057623177972621311680243850931911320,258751332390438023414042695979978733633468710172868269260166107243585022245529,28383000809649264501276351191689605504304962593285291501244129762358377114,1904750941246642379116182478539333108240399693117991304679285359967879197956291227,38874100146902976889565610977183036645750908762575416435109890368020724380,1904750941246642379116182478539335666002069493388713893455921849655673571817568925,28383000809649264501276351191689600062445547849884439121545569362186091166,232513542632646774794455868962321248323933360788642818179891218098477863844511,4233134566412880139990878834584790670165529802628270785609084435020448,232513542632646774794455868962321203689777851643430672022354761731566140701346,42186938393362447507534293791076008862928577161476546193831124469630122659,232513542632646774794455868962321248291268248704676950257645144573616719542948,1556451664237289687292726312882086421618492139756711605311693204158844718434513981860226480805,388112807085252210488813405794372255737307062509032124380422558032465507924646,34236126601859718024409455037732875531730172158324172704630368804631526055,232513542632646774794455868962321248313049643257230141646261753021526484761256,34677838368054314106805279412918605160689639340399512258377229060638259881,232513542632646774794455868962321203711555923126479718350928676100988986473133,34236126601859718024409455037732875537051465201360556063885081038931212974,5567651926436836809826896081392262387374595090059341139418388588935865,51628696580425455763297601187363298705728040631492865401567931,6302292201365414681396870653499890784561935677505873918652,3464738239794930651962544105600793217459629668921303130733860162386621,232513542632646774794455868962320579165456482896164799457585894268939120425662,3464754695844938206440250297725035394646002625743617094701940661828292,3723877189608053106897246239429,742385843192027545080798489492193761578102176281574094,67236926099763944901485912468204850717068896058064,422944692793911712963649796339694951789815957573527799088555506385,310722420692702745270631126,310722420764760339308690136,30039864862509391673931046002139496857248174457554010731609801075910261469,310730685590804238227749598,3666975686402716704302871517757378427154964752288929763231883918064356,3464730012272168550895210418708168282340673435341396751981303003626216,1350389322679137316051125133455151295281903,3464721782338288239654992377308763666916822728880377274560217605225202,310726995683391408845110003,16771407330119789150206253100600933288502868725,1904776274189779727450479634471666657005984784678159411771127254092949598597954307,51628377713586938750068243597640788776915652654653954344631048,46051916347565163228497757073951143116301198185891957056929954025763519244,26045809587342426999393152370831339672359468451613216773666376723564495327060518124303,345601252444217380435244067840340707875160266203245473521319623252075233950481,855678739122047290189595479593286904489260874407646121739964594107928419494522324949069708662997223521046,28383000809649264501276351191689605504304962593290127499778579849466919707,127827129175539428875756193838209642658108374854147672078513676293760419997904412710550303,23131806249003833393013959510596061315319307607832669199733889463555305242393012419364,422939670229692228157465949939221803861849880350912297450698193703,148890736853529303017681426093606124334,1904750941246642379116182478539341512900713967133375797585196401339032426836671301,102809362300430792425645922822543110888353570494605203440873168648236826838260835820992463071473711943,127827250681273517518108924334539813699183282406546031399006279867320243501565284279663442,3464741531808479636785335988371373691677900904304105465924448853179226,422940675326108631844932686214309032258571921967482402367014714346,151550166400760102812473637613403290608,422941679662446159378726255911162189349210144250550006057815784433,70273707396106563672624615394793364500605755998880396115370591821366062250929312754488795663044459519]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 475159373463163070881262005056902798446310051832724298211700794163138675440469395547915635808351928275194574623864905575550737919446710367017370685098443178891966977664237577044056949024167399909797411981405290963260728243840913717364775988140925093815563218547511141003532164986711555255708814002887451055282748879957661482442319906071896717706255669482322725390664989499118352443778266542231165657922515311268076568079101825591957486551030800033174383401263056994562740098426931745857651687252561008972522508689695212580385346743840172330031318985305720801190238285492582887887603115128223409323846724915760203955197974371907997321592690219753015678853902942902640662844585106577245062722888403384583902234142966518590609077701380952374641909938473629322067064295068458825007286370570952808386310905343734872984673592140039404798305504249616530433751709264901160714486094168266932354158956306276151334836178556628543757119593150325588426124154155244397631971703576324514944729608419094009456937634836172958827005197142659280243438868019010972401166070025445405507675363786684179937287662221377585558327217516245954766388684032776713795108445781175785268940374836074842249540234062640675352430268190341197963070008746543571424222300372550701836562722443173231413704959037071932707569922048771900848954555948359307728917404693880172334511677729932835263818546091832657005177774586005408376500606594856359265100603765116300763514102394910306756654855934305002725067140445985711687230861902590498358944939987704195403789819308643187639112232748932112322690453085631668968874891530541284662020490799814795479505832555315525843594356685745416753073068315012443891657358209828882388520320668864219011441448757198101182718069151202476403181254179050646581722914113377698755485502496209838141017352096051473130761822559347523779695325393279407477084286114853363079880153518789570144450433695905161653508491436322216105580293167336419187994667732990514837240468475231410819099495758155267588772330131404766375090714033670316405812246364992499763793860075134609362987561104942375162216475524223193368497862298630106871225464538504339074834174551048567502039370721009107062044605072688344566333301398948538592283354558513905035085203279487270884275371922126985926628193589139223796900221468055292154216099686768839593315321862075821573401196339835385018872913722116076810962331971874180300864012423024257141947721111344561950122117303225211845070433086617126706728446080157121407586799103211494554226498353878289392119815232097091745975980551873932021552438818446437789038017177931725646552065817291152468302320483887994604670649030604592560346668917513852976581750203832500334421714361390721977298291052154716354726879869050252289903732441774771187179844639042320382987803432789538973537851187978919549173862960349262628989079910133061996518199321871671071698544751904915178052096007585884259575238694928297956060993914689528600311611421227848262041252888010955818177402551651955309795096744001990772345169238165925810778075327175087772462523292945409965099329322689849474714144845639373598766386351249920108758864356615291292019018831442978388078582352448562886985220395305411030216070214985775269362277779916252020561971669846383319894952492075966700762575927222130918281760853602646931153006978533181165506856229958433861497254962756978982843625593242693907410560651686509420755520540245013913745453555933249921713786388804791543927247884070342496253)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6302292201365414681396870653460271864945193903578227686614,6302292201365414681396870653460238014431948883602630262162,127825975641762350676661581161283431809566726942644423257404703056841928483930630954171822,422940675326168497509804042184854476073056288401444043520637943227,28383000809649264501276351191689736177387132002414533544380830744449400258,28383068260527979823707656728310739683196847167475442908881702376520826365,1904773562521476269387865549538022335846409246105185548922214085055944780892356095]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 21177379102880906145427286483094794405798328283509968917564554619843987642590473292438145329427624521992233629105351910627205087914268266157018108505059859707055014319278480891979934324224728428723017675160073236174354703306855341551927074867158599275554397857801790030094295948095214829225322066797890942891145024076982676321403286829583778305217631608406511614208143327136488603358652271261784031481312489656099468590892549989854208762813464516464398998260433445378520763205972253305767053916272672955027713336967570040748052638718914918603912395994314086546385243278433432696413332723692955042408880572690824592764903248890439304372963237143225873615870529292408985276208303706747843719101169166384078310015241758665043146129615952325262191549235566990375678704272978150204799495168640214164068413318552909517227099132273381627704585793725967092142856806103421998046793344076113606526287188105776855720499249380629264121822714288599829535718022145596793557511139011402189401920436675398454540972963639229946438987326246338893936095733911877739360404224809645906648622871473350095344915077267405386168518514063467233862316426653588059202512491838508681250340875842455701052834964602318020766325193373839963142381543004634456700705055869715269389395657238979871171747141630937477571027592911728442814896087809331232088717940586631569834239878353748878911780013853119468662689163948150234130299677789374701373328679535952051530486199992986868616621937467453431949358124661958305365819796505270992698920338883319703309555509282496870696777136223639118359512413225541426671396800855755758945187941251957914612569809120407873229474136948320437581928017486936988315141545752261397597101654475655825695266109504998946797913280274748355286403503072565124359218108199338716225788897835732176612125449481751611651645626478197730073648978589070922358609701799321900101649393002622068807391848176975064144902275289599777559802872338757458055126696806181580657335085703390382533861719210764850191699123908294317749888112152384323037487076331439310906972428471586553679296476071168923355911893578981756032651567506854366846526510515857242133187203370465083775542815609051120768070456944913325118971260338946881509518877097675170455200227829488407643934370085973423710270582929174795263227423822956275919401506027808299920280021663465893034703724861609332073828996376335920906595713834735022530139799239697468020442944853843446426459726214624064626815129680233852103157786550822750901632411041110591575814933816796489565729160659587879585083912373479883968306629493505900119867158270595442866922017631576126397707242125509795759089057324427083496466418675466587414206864162566635236481273779243068465832070182826751976161240557502195608745496873844207204042389426364990489421957456807302716655961937858908702151094287457586365)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93911471983275036236597160301509849686709667905417]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 394 s23 15872 (Replay.Compact.unpack 394 15872 74624543253635103870624205080140529603655637303346661057997857872019988934024205375965921227910990428234645471911633015395613691014188997056419219082821505101506426339374938252432214703353931188229963673104701482547715696586166968529993319229331839673910354080963069936873448958618979961298443122869538830245377636568615712607101589594751249875215083758732493836455664446842813454125278802500849680837370484606185921035931880408890797730221609870275560328203431200420209415356073058033320146391784187998118374367306095903397410487792937875471569145284091777477665802448228915771206424994815722943165616105686559688479482578487638585998204109153426928175665549211021568070529128575367211724588771226608877432131580984446356381933235498031797487735351619955315466462893373600010081901745595423400293999832221717801451858792467010858531629186729420039896796473361436331709325213558192324230172145151977454620965390093762944682592369664900843199555241232088867861217667329859439369971709740048409049138578803876988882960815817472446236252821454612108774549890917811852579294607268726148084415648744919605290591957136597000464712577261764066363394505069705757726918843388612347166893371780408312491793016337068735560912958904505133093432439585834027103266832851065205365393664876424561547941443100500520841261067013303403848666820708012623088986783905844170982224308774286242172931321040581253713376347344218034837364231470050981791460956137514092277102537055996207019408191075592391227365795714250133781866020248820184938988037733567432175689990898968636269087479667182604178500749434097327473870830609206327262969903460954149980685441284684825830422381013531826738959103162422703609800106619045454705525425320998193742747090512509865880752816915186818457796806754762606091939882569545326864812820249424187902644370415806777414781419931276982115700327867021303366470137145897220801661959956392957139105265555192306220532055789657267200207828007710906714289619855890083956336703036861836394699804375109945607248143062890880070414206468465440975057429665735349913134426259308195818632907768510432682392167661725884211857517917054305085)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526952556223607464670546572165862788691811851913466671529984 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16265
  rw [show get s24 16265 = 231584178501592337526952556223607464670546572165862788691811851913466671529984 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337526952556223607464670546572165862788691811851913466671529984 : Nat).testBit i → i=40 ∨ i=44 ∨ i=53 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=186 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526952556223607464670546572165862788691811851913466671529984 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526952556223607464670546572165862788691811851913466671529984 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526952556223607464670546572165862788691811851913466671529984 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=53 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=186 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
