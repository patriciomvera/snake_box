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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852209157) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 42332338626565) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (leaf 112709673787525))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 7527046280383705464964)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46732801122323) (leaf 29138736029701))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 86321931657363) (leaf 117108257235091))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108525670533)))) (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (.fork (leaf 87421443301523) (leaf 118208171548823)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854))) (.fork (.fork (leaf 1253401) (leaf 31338296188951)) (.fork (leaf 48932092846103) (leaf 84626873552489231146975240)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280507017) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 85231410240267290920763402))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147)))) (.fork (.fork (.fork (leaf 102814874558611) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 1286173) (leaf 88521223397517)) (.fork (leaf 121506572230797) (leaf 121506572181645))))) (.fork (.fork (.fork (.fork (leaf 121508719730837) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (leaf 122606218076311))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 53330676293663) (leaf 53328528744465)) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (.fork (leaf 106113677910173) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677893777) (leaf 106113677861009))))) (.fork (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528894275619)))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 95119098552483)) (.fork (leaf 125905424130211) (leaf 125905692565667))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 125905692565637))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540203047) (leaf 96218610196643))) (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 8486322024707295297670) (leaf 101716168319113)))) (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 90067113590792198824411146))))) (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 97318390292645)) (.fork (leaf 97318390292621) (leaf 130304007577771))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130303739125901) (leaf 103915460010125))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 97318524510351) (leaf 131404458762415))) (.fork (.fork (leaf 96218744414351) (leaf 105015105872015)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 62125695688721) (leaf 62126769446929)) (.fork (leaf 91880723694654925561987088) (leaf 97318524526761)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 106114751783057))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 33538930286629) (leaf 33538930286613))) (.fork (.fork (leaf 31339638464533) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 31339772698647) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (leaf 66524279119897))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553))) (.fork (.fork (leaf 1531963) (leaf 103916399648923)) (.fork (leaf 103916399583387) (leaf 105015911276715)))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 95509714830349899919622172) (leaf 106115557187757))) (.fork (.fork (leaf 106115557187741) (leaf 139101174472891)) (.fork (leaf 103916399599773) (leaf 139100906021037)))) (.fork (.fork (.fork (leaf 139100906021021) (leaf 106115557073053)) (.fork (leaf 139101174472861) (leaf 139100905906333))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691307167)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 1581121) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268019740704) (leaf 106115691389089))))) (.fork (.fork (.fork (.fork (leaf 141300197744825) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 141300197728433))) (.fork (.fork (leaf 141300197695665) (leaf 141300197695649)) (.fork (leaf 141300197630113) (leaf 7121298999747529801888)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107132035271) (leaf 114912455614601))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)) (.fork (leaf 51132458688581) (leaf 42336231399437))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62127843418185) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 132505178579089)) (.fork (leaf 8855446076609906966728) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361344659)) (.fork (leaf 51132995625029) (leaf 46734814781461))) (.fork (.fork (leaf 48933972254741) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510599237781) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))) (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 122609976533143) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287332425))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 136903762043093) (leaf 136903762043033)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843141784) (leaf 67626341195851)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (.fork (leaf 53332690034719) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918370892693662) (leaf 53332689952801)) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 55531981545509)) (.fork (leaf 59930430971973) (leaf 59930430971941))) (.fork (.fork (leaf 57731139018789) (leaf 59930162274341)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134706081112293)) (.fork (leaf 130307766132901) (leaf 9003074085041039229092))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 108807751456828358694338600)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627415068747)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 68726792478821) (leaf 68727060930661))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 68726792429645) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 62129856929895))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 1974385)) (.fork (leaf 62129856913489) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419314385) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419)))) (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 69827109511283)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956299993) (leaf 141303956185273))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 114248139091603012690067514))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 68727731888189))) (.fork (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 141304224653533) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002305)) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 9482770506747171700960))))) (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3227913))) (.fork (.fork (leaf 3326217) (leaf 3244301)) (.fork (leaf 3375377) (leaf 3408145)))) (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3522833))) (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))))) (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3309867)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3178801))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3506485) (leaf 3522869))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487))) (.fork (.fork (leaf 3522871) (leaf 3178813)) (.fork (leaf 3277117) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205))) (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3539277) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3408215) (leaf 3391835))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457383))) (.fork (.fork (leaf 3539303) (leaf 3178857)) (.fork (leaf 3359083) (leaf 3391851))))) (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3391859) (leaf 3424627)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3309947) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 1695755))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 15033171979) (leaf 15033524320))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016)))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776))))) (.fork (.fork (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996))) (.fork (.fork (leaf 100067101294636) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12214460470) (leaf 13893025846))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [27, 29, 17] (by decide)),(m.upC 25 0 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 26 0 [27, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 27, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [30, 27, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)),(m.upC 31 1 [27, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.upC 49 0 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [51, 53, 57] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 23 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 29 0 (by decide))⟩,⟨(m.bitC 29 3 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 37 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 1 (by decide)),(m.bitC 44 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 50 3 (by decide))⟩⟩,⟨⟨(m.bitC 50 5 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 1 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 60 4 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,81366276542478,151742536912911,310099059052560,327691245096977,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,59379802542106,332092513292315,340888606314524,340889143185437,94568470122526,367281180872735,376077273894944,376077810765857,499224186818594,19596021795,23354118180,27649085477,55572729895,57720213544,62015180841,53959954474,57720410155,62015377452,62015639597,57718050862,62013018159,178140481753137,230917039886386,160547220000819,230921334984756,195732665831477,442056560644151,512428528144440,459649820430393,512430675628090,398961164933269543421546556,55572860989,58794086462,63089053759,55033827392,63089119297,63089512514,63086891075,34536232497912903700549,204530908565574,204529834561607,169343313154120,486040249208905,521224621297738,459650894303307,486039175204940,521223547293773,450852653797454,521227842523215,486039173369936,521223545458769,21745864787,25503961173,29798928471,21206896729,59867893853,64162861151,55570829409,195736424386658,208930563919971,477245766996068,490440443531365,543217001664614,490439904563303,270505364787304,490441517404265,486042931925098,490440978436203,34536448719079703908460,230925091967085,244119231500398,512434434576495,525629111111792,512434432610417,525628574109810,508035312357491,543222907768948,525628572143733,270509660278902,525630184984695,521231601340536,521231599505529,525629647851642,525629646016635,516831405510780,552017925083261,31947657342,33021399167,31410196608,31409672321,33021464707,31947067524,31946543237,31945494662,33020809351,33020285064,33019236489,26577834122,26576785547,22281818252,3664450022650534889795930886285,66311590030,67385331855,65774129296,65773605009,65772556434,67385397395,66311000212,66310475925,66309427350,67384742039,67384217752,67383169177,60941766810,60940718235,56645750940,302267762492004626020765853,274910391472286,266113224183967,266113223659680,266113222611105,274909317206178,274909316681891,274909315633316,257312835670181,257312834621606,257308539654311,547622564827304,547622564303017,556418657849514,556418657325227,538822176313516,279308438048941,266113760596142,266113759547567,279307899080880,261711418069169,261707123101874,560817778692275,547623101763764,547623101239477,560817241297078,279309511921848,274910928015545,274910927491258,279308974526651,279308974002364,556420267086013,560818315169982,560818314645695,560818313597120,552017925607617,552013630640322,30507002302834934255472677865918661,2317670402008590994683928187080,3723878398533908715133967536330,33945864616760112255181,33946116849130403926224,374793864665728548109258964,295012731564574974149791958,2525699939344351588941450088664,2476109802223759500190707257561,25962752079892577304352679485509851,3367337155829698736959615799516,251482546378130106297258206,311907879299243541086212320,23909610725211147210977,2416152803,4026765541,6174249190,10469216487,36780085481,38390698219,40538181869,44833149167,3490025713,4026896627,7248122101,11543089399,37853958393,38390829307,41612054781,45907022079,120960507810048,116561923903745,116561923379458,411265404080387,411265403556100,391704363136410020340699397,391706724319651455163306246,31289353326164871090439,33650536567599693697288,394124871286943072905269513,33945864629959086248202,191337842970891,200133935993100,186939257491725,472847183614222,481643276636431,468448598135056,481642737668369,226526510551314,235322603573523,222127925072148,508035851194645,516831944216854,503637265715479,2525699939344351588937154498840,2525699939344351588937154597145,101210296603,37635807919851809476893,2079965361398734984301899256095,116241502496,111947714849,310730390442951855835975971,110876397860,20203726429766389912307142815322410,295012141304800008190693675,473913975381508598435877164,494455678061052546466844974,22068380863841420033864592079065391,295012731600610359648588081,113021456690,1911609144309427916660282003764,102822875445,696982703006230876627884922821027457634617,1911609144309409902263651832123,1911609144309572047243131523388,1911606725867492890238977347901,2337464144601039569515252420927,116243075392,2476164204180808097877741506881,2416744296976998214624686018883,2060145021258005580073207730500,696978715322273208257674721511243397075271,36750364204313750999369,85080409585223917500413821525277937994,2198811229291259196762999066956,102823137614,116242747728,102286266705,113023684946,110874038611,101210362196,113021522268,83493359965,1862087914042038434918423728479,478750269027835068952154464,484784271504135513069195618,3723878398533872666537954611555,102285480293,3819501137640591719,3070237586602510439716137668968,101211738474,113022505325,28485177916384302305646,2466236504464184582819367489907,470287788290532664729211253,1938474340153056681989179226570437772317048,470277161668759962972721529,67797605706495997883648211980384342397,3070244840157428127491185906046,229719520423821929511358847,105505788288,3723877189608053071708579172738,102823268739,461828407236833154376339844,111948763525,94768894342,301056475002715806500065672,10304702166201142054406405964435852,111950074253,102284038542,3783299521305122734857978089871,3525797111177821447951515521424,4169529558678970041954773569938,114095002003,102820712853,284125610047548079492993435,3723878399419406515654096589212,1733320387077744279796490441118,297430878405763610013012383,1822452069906183584195434549664,207959003208440487017451938,3763492480381408740881655828899,3733781915305984538622387294628,555392668548685884668290331002590109766054,101212262823,25151356598886822673028004585443752,3070237586602492414317411733930,2060145021258005580073207796139,3723878398533908730519077163437,28558900509164714133691707377095086,2357267558304590876233798455727,308312391481982579375968688,301058836456188620449812914,24989077542822864908519858592584115,70456386216624323759461067773664432567,372358007887384040822149561,115170382266,461828554846790351815905724,3783298311641415349487571767741,30992789678531565876414272769593790,30992789678531565930457468298039743,30506011840789780536677421177147841,479948568225676996370371011,250273620792726850219020743,479958604479581744309408205,70457359891139638563532955323616924112,110873776593,115168022994,4248716608564269051576838656467,116242682325,148890331274636482233321178899412586980,23204007592447390939370031166296549,30551285371840016159206,1911609144309572047242594652647,30551285376234841641449,2832560357779561272978568679916,28558900509164714169720504127623661,24502240263406274219370601326875120,3783299521304960605267365433842,114097164787,4594210436187886071,233350430241601706659713528,1911609144309409902262846525945,30551285376239678165499,1233261858865769901706214193602534808509181995112894975]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5777862225076789777641364409584983232256762707678522094739137589655921868607873306359850855920047236579674898418182882667752332586723434428223052888472260969911032916718425524801112351504082974398886543057808674360826648098295131810304794039459984669610687021150883550710380183083026316531446503822283640441528656282056817658791063386022869017470887155511530848014676091076960056130434792144820529936696890845586568737855594432285941611594738786127039140236364523544950745972142833498651418469902371582330336818375456226505661839835782190649523454392008885052122829174555016683065105026546028371446770092923358151868627243015205811662546932598919023115607023780162130349696851853182319895831485747879261338067019557581514542013757083309593335390938176475986129235670332278107012341332072584154857373712489349766035128273178737616302104815677644326835727046757831302505318983442665425036483301913115924620771252006165674187669171556312818978422810877118786599443576244162119587897657391832302074256446386743706328970745940702443351849848909941228046895914292627992022672517068439261294247827322048934665610925518026969427485396256120867139685424527497930090719487858885309007359755906408931048933694871624014640857749671424692657680254774419555714119926389159336905981091722635135564005799049298331471699384014106006188584336149211040508312460339322433904945780459526700367625734199698278175301463515469538773790972480660319009992681500125441024159734507397105634842653811894364858154409803340048414316778247707393826517925838111099025331513060103550940473048402762635172794643212442468668289363369818098750236473214399170236078014110561482289831987249069502057612256121204171515227191275579226139498482068025133493697868368116350444440208146085433869755174321041060044964241313416586436204744774613361469853114389739404557990883912913710779871774234313086734649022511604850566405136178186054907145510104642686623160925861482412172402300958451825206143987039522014409476554217173803098943497694859778612794029757915545878447724496751117169509850386236930703394032688114155611902860270517111599909725642598828749404727990757124330989730012223896014744331321021980220867662417490145073751831045161047975096858749655622186536069746389387821699426538660521677869301566927193965270771314714300924443608007261867336887410261416545643175393931583546394762042951970273000194131135375616512955248890749412991558685688602548905522042887175655295037087612217106262269524033063231596844247746183677177563481612154943224147569544487417710938378814918114919355319113521110234373504505001826652826696689210897112062291305300505361617343857285860902190166787755837323964504325334091543385673907374326981479316851175638233869042430406906608681338878768842828002103731538628023695708825093977072582716428170594913172810488652750323307472077945333934749684127875311689044872843287818175218147200871486438338982197957283388003990229260214312646581791181940020118875486364454543340138909879934045006659303784312925130949237596428501362931539935335888995813103520094049672702210534873849743868759463365139212643098784179986293751659327109594767933037538141276995277290515056614203437224125802081913783697931158401473648551431364797865014804442427582680856848988894482375413306141090053343798655283770267705656988648188760947474900530018574981388194008822132369760578905944953311994098334467442816136698267677927170947173561147595783442201548504574839632095922780752693534673204301060237094140904452447432421161489960122419414107693597347052093615428349550331012768944322062853343080113351954710199894944131338278211679820339514454778907050720490571581008205763185929827836003298945283271183360190746241298709876552970929172608402269182547427140836432736391115342127920311885781707087933648885001424156937643214243785635354455358944902848108709672584209111892782637506902669717469244012693414148914050159133886019368865255613644103366971030825859287824388156640153005878388259237275161717597374373138506343078224863128654335298517626014937936446958012760768172868561499883806513846749225919795460213032061437950490542856447251674522110400258493909225029935583445249959881830188390808313399833548573877249059615664649099487185118212456394651741470416920072877857045147031697278941981887137598268243970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [101209379355,1911609144309427916661356007977,261155133526676654000935466,2139417916241204956589598675499,3723878398533908688737902826060,3070244839271966393151471260246,3763492480676610742045980365442,3080101211478870072072065389187,3783299521305122734856098255503,28558900509164714133691705498047121,3783299521305122776637540635284,3783299521305122741453168022173,115169989312,28558900509164714133691707108659906,3733773447659456241663342318275,5174208487369903609687018976162391751464751881,249905248999747463862172501622948336399,30506011840789780536677421714019089,3367345621852282965716307153695,11463802741638542374333572074770861772397482854,302259497341767517109326695,2416735833167861145130045182825,31289353326164871648107,22717170333585490824875045145940844,3763492480381408776077034001261,374776154674522877107835759,2079965361398698948907810526067,3723878398533818651929728488310,114094019447,113020539768,302259202175810550217937786,241814238730091270764696443,461828554846790343225611132,3000909317625070300434263118717,116241765246,29856974740725743914863152077509503,4159633293247878345022501786496,305895129976429694563029890,34831632655246777521028,696981373615926283982748220930853237166982,111949288327,2416744296976998214634350711688,454574557099129818909021067,301057360662648111433388940,3793201823100090208032274453390,10385851611652834860714722671235987,23204334447303388507430738125689748,3733733552221550857218802979733,3783299521305122770042350179222,32470161148251430589336,454574999821002989960434586,304682956502802060767794076,275668146031837441188991902,3783299521304906568672933286815,3793203040733890052314860622752,2179007819572186580172700783521,116241961890,23909826915584906826660,4576057476125529000,127895220419994674564521869248765150071068923040681,30507002266568192810809319411684267,33649779844097590301613,36601258895891119215535,26861378024972473799601,20284846164662158320711406885868468,23909718829193849738166,2476109802223759500190170059703,2505820363166608626787749041080,34684040540910610682810,3464771153100419061204723150404930954912466182456679226582232403940285,33059484033738884518847,20122527447360128641001240997893059,288967363785980987213878213,2476113429001218344082526770118,3654553752791684163433583875017,3793203041324257920268679123914,23909772878986988360651,32321614270791040504781,37191554706249824998351,34240472037204135482321,102822351827,37486702611429177889749,470287197922664710911759319,459410703171527897864082393,304684728561435151883965402,33060384698677232178140,1911606726310358863196350616542,304684728561435138729612255,374785156793719442012574689,51628990822562457322610605434026300758649586094050694214849506,6302322144247012275083873639609301544537093304445706834915,6302382007354300410764567276121619114960158310301997339620,51629113452142761515822965255412110695216663336483784739918821,51629113452142761515790277544666938578767531302858137252795366,51628770170146625147979690881558970633780811546077956314371047,6302367049981213082238523521016187143833309344825907483624,6302385008913332604373582407895411561519054876924995572713,6302310171625420832587507987097957985344368162927063471082,6302340103178730383810011760084589331867484571305732609003,6302292212328104383304561805943160461169633411277513954284,6302382007354300432556596139844786200152097014463814046701,51628990822562457322719499779530765374050303899063484220314607,3763492480381408751883483223025,33945288098829181195250,34535439789602838221811,31584104809011551474676,29517529023204852634613,30108185121534821667830,31584104822205691007991,360268454363168795297649656,340930363831955191593767929,340925640961069163683058682,336094070185633119124132859,319167042423477278177629180,319167042423459685991584765,324003336069812544786797566,3464762926983825858521502701423312707949657579063526405570737235956735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 17393648388546442226808471192852267840610331054014543776205984565508205025264552536121464231093952612065924644298936984285706326629724515961375357470013809511941056544296265689001196782470345267923592346240023974654385339003809875788616148960103971008006431706016542149693786331370630710375758727931734565004386001154819095018820296676864113891745979784721763815961337502583023084754574431061719386807491570963877673465747867086505696685575458675330285665087626983478267777659286587660634085461408905338152168441183756425919735473789508342631350144477662806218369536041524564166735121225251324303720853200466690390840320074841944529346655982979541054933432990514059383548957690725537320074550333673397877671209371275676971357615242088647655796972060148532873688760866987696397005613089744654247977282605061674975057454327042146746936174528266265580050782712369216595500144534637344808630984540700031161381590387906326012261102733413802416694494758374561171101511737642592528829086130406035742084708509951788750101807011101025596635717970408005692808029838344903612060320293798701316720801204537699397750888392677690595252726472199194326474060931065192785042599365666030978733655313187555053944157765206210746897003727312091343444650169832928017355127658745452367113496664567998999230172114637850975938585463318748836215320244563636127252356993144599247904250680500697518220532955786758970770163523639321029940486232288997170643014947872396872972615625952160565147741013802372556823108108565665624883278377290084779363373816030007591662597835528913988415703810011428630753719209678538072939993096255913221284617594461198499460399535799560039451185514867784995619279749633148418390301465642300351800530427430170946849567613741716032624733517674110564968314794776821565166563176394567016495996396131813941937560720955708840028492441672637889496018553738080178466116862313805242076744416949393633559919267686247644751634131552019334998312416936181191757411971189128164794334113228173498599007687486962628261029252005119395410048174032677936622916035455941520899623895072993135260810338815287935461247639913199059575149596361005579282707997998460175344345228281063559143880412890146051461849503544409712031449797036763636740016968781100644054254499631344099969808502165059200077008217805844812740762320356592378865887290313455058151127488833759623982049181396477622199342622255251547423294402215590658218722582180862843192590716514489906630412038014497468777484172215863786319717693553024290303535653980946938232072522242514346348377699751147331169419441119204365592430764046157288666466780790856800655083691008059295653747911377846092189691728400483940974553189805052721706872529838610081755735043710832652804204039338503480213956565250921593243334534986960085828500870900642242592447294715302730526708726104687593899385141553361835207958129404584454337791026315308303948619888194411265554941540509074917710245584353314813727079366461114547378431462504922160555911340670742295890256300678491621066822996947529236301871132798910625968990252127781713201520658084571109271879642634099115130573139194023244409639909129923664715956766441607920958520043189032908594768407561605421823248183670601459711765484212786453565507188249936142487402572194524877258224735029022649531808047056832277693809307503876280484344904924451290349580)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [422944693235285405837634045442348933918248125352358311393129534464,285340291935918021595534337,308303831273901293110203394,233350725623694065024930819,308303831273901288814711812,253902021312832249476518917,282918750245189330402219014,454574999821002981101966343,253902021276796855387788296,374785746963422407639733257,3723878398533908715125376586763,3723878398533872686328894493708,236630168396478300677392952305434891277,67796956609947007405797159546214552590,493256788495342665231176719,493257378863210619048629264,4278451353337037569476274820113,4120007117861997082942353642514,4278463445251997265129083442195,4090296556919147956344774661141,4090301394983969988251246466071,4209138803052015969734732485657,115167761434,115168220187,4248735956100614165207198209053,4129915473879630650048376542239,4129915476241102157048018441249,4129915477421837873158001595427,113023030308,475123491568991181428036646,106577564711,484794898125908214825686058,489619974782594029768021036,489630601404366731524510766,109799380015,109799248944,109798790193,6302322144247012275083873639609301544537399549220368028722,6302322144247012275083873639609301544537255434032292172851,6302322144247012275083873639609301544537003232453159425076,6302322144247012275083873639609301545422879293555445470261,6302322144247012275083873639609301544536642812539157451830,6302322144247012275083873639609301544537147347641235280951,6302322144247012275083873639609301544537183376438254244920,6302322144247012275083873639609303964159962238351853360185,6302322144247012275083873639609301544537039261250178389050,6302322144247012275083873639609301544536642907099574441022,6302322144247012275083873639609305173085781852981028066368,30255578934535570723905,34682797512225863111746,769322778486994541367587894376111883232045950494446661,769322778486994541367182137244104548429104519377720392,769322778486994541367587894374901038951047655526372427,37339633152164432024653,3723869934872273547237672064079,51628377713585842445379830012057375777891261305092167024645203,1733320387077744306186111587413,6302310171625420832587507987097957986820522019989545686102,3723878398533530386369204687959,3070237586602510439716138194008,34240472021809630516316,6302322144246387794324630114311864300875838892099872625757,20447046011897116604632826269275231,34240327906621554660449,28383135660396857411772466591973993919484014629197954891349464588610966626,51628377776446855234715809893188858479859665388614313175290979,37192960029468036306021,249913038346299138246847887147439756392,167502525477800362327216208234809529451,3464738239794979691823871255800914243336922398835188613355764245206125,302267467019820483630142575,2179007819572222628763344966768,3464738239794538258273006175805302671681930962037437780728885317866610,696973397598874853089400212353379520746615,696973397598874853089400212283006481110136,2416739461273719753907621893243,696978715322273227600782983254887592301693,20852813059522141571217234651485310,30507259808878185001849201125790849,6302292211961613789702615469987787214039808240376310273158,2476164203885642158507327034503,2525624985795799388758018593930,162184639830051325739460439622682809486,3464738239794538258273006175788969118069725915791491289882854751081615,222468326869541567297983633,6302292201365459282881950802772937713264213051471478264978,2476109802223759500195002422419,308312391481982578569745556,32764300128355721909398,3723878398533314149815147074711,2773168248785530329362929947800,277154422952952319775800802829289526429,2416744296976998106865030304927,162184964348604980624268238839980659872,264782796933714012697236642,308303831273901288814613667,34978161647371867460772,2416739461273719729718365951141,3464772800011169785757754739175929679478627433810489845801738317468840,2238410805652363463629657445545,2179001772729533281170834887850,411048357058066173695497389,27585226001110549700297291700278453,277153449070441320806481346283101099192,85080409565402373451361176314947867844,2179022327420179975438831588550,28485214011174031922376,85080896402689045958799755536240186570,6302292201365459282882615416731216089500973058022402561227,51629113434178348185248886741462508680682529932286362272535757,304682365432396758633714894,29856974723800044570495395517994191,299846662153940440689710288,392916535835196397548016849,36601709328421623698643,37192005138780329481429,277153449228916991009307096971806905562,34535493832798366831835,2337458098201018016701543388380,27599608148458812937438,470287197976725500236960992,4040787420632753455921579234530,51628623005672254817656693508440224684594380130750886709695715,422945295689956376278911080241129402691129096200852648582211572965,287759176754973586400646374,287759176754980183470413031,6302319152918803731445886881045222765243959735492722169065,275661947511497510402856170,696982703249649489134464017534816590238955,29856974723800044570495395249558768,19554580314809042693171859540841715,295010370201160965587342582,3763604910925408868345193043191,3464721783543761513018341919429778286863680859391137583421255662834936,51628377713585842445352602770162326549245443994927904450811131,36455018197933184128253,35126023839124121130240,32764840562511371801858,2179001774795568621825156584707,34978918342278345528582,14280529874316782128285604215362824,13955308070362652726132898336478473,308303683537808117436683530,3783299521305176813237878625547,308303683537812519241291020,28042438110221288936718,227305653569578170133058831,227305653569584767202825488,210378477368560881979757841,207956493658659112690783506,168822178809387606603971444087015478548,14929656121781454110424799922885911,31879811277092125316377,696981373615926277933396179854709102351644,295009779833293012843762973,209169109619915558012523806,33101942368427631102561061720888607,285334978570979689565918497,270825064307981805053515043,3464764567867921339072558913196791978622670507172092101764959568270628,422942282509459944852338857412659546798115514924504927716091761957,696978714916545807370400975241938217768231,2218654543006877775699351737642,30992789678531565876414268742538539,2357324384901914691888170341677,2693894148418124077380078540080,2297896001934774965064701187377,2287990063768852693607158781234,301058541308287839143499060,6302382007354300448890149752049832446394078171188688196918,3464771149885929881681484166685297459514899512041417411235180528932153,10304702164990592849198520632841536,102820189505,4143813095423579458,461828407020607583086941507,273244834714925284021343556,168167626293139806569753700024512582981,2080011867345974132072969990744461946950983,4050661917871631396599383659849,3050424501049698372587767829834,18243686561005654557808087485114705637470836047,84415795567535305761764876140239885650,20040902584573217726409714872489303,555407955725550533873889756378362844353881,3070244848864273304883368334682,10323273131373531958878941419881065943535282471914682127713,17525824341162468728607610947966308,51629113452142761515790277544666938572722607056879812026439013,232516856104535910112280808627385040102020311198668643176903254978853386720616,23204334450932379557535878146889066,27599482034482358162795,2416716488878863553430177355117,374785156793719442013099375,67798741600669224645452894423341995377,769332645005785291386795690161498746432113284383905139,422939670229698216295138728742728205579707094422735832540513703286,27599554059083795338616,2188940345103552745353074447738,696978714916545803743622939935099366970748,308304569143664240955299199,10142413177601617588666006243120515,28484673513235432609156,85080409446566169586263853060223276423,301058836456188616423282056,18580598798834799138829032721978807,51629113404235466498403212301991270916419238742922766037947863,15603949493766948762684661041039866945118605034690890908111485587701443645257530349043,51629137831374112060101605745356360353398725733560203989390846,169491823686772231328023404947295901183]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 249625850556921254375972538772791726802197859048434201842624792190495061949437192413715840931836891784539153122588931770644637639207460971849029354329809027194807139639610154237885483369645368570191233906548835967261167982683549680143163585058031468696177856899359928030061576664260889455849604622203533805598099489011563555595997564972552216941343645937221743936789567780555563892604529128212273538912721958592041364038725761671664120917409203513862201033396939723551862322299090849932330743798327396508193161917922464946690085085583479104215545386424273203859235517146895191410714826856111227588112359673611303148233864210185797008150183185008410293613130712219065509426781128138963552735733303524976295218234487776607489316161898297125147427887665461117653615727266310377788110842914014863006295155365680318001233688235583457426913845532025689449505231868987536151457647553709261425130720222719652607259433334542198269988511157563689592416508890093944218685724987617755246071604742822872455563371861760583123916329162955182942347613059548936118366491116266471161029622284325140958481531065160853057388265789455878419421388952302297806966666706829363863102157778688402626435918107951338494419288752185331373649765649997427169970266764883139412015200059894108178192847986938316468735372330135535027235448421158357604987825045199983573826175052921567250857649146073560800300821459780412178637072057151884333159942690329500469533959675108137847548924978650458625839490135586143197546294897680740080047681908317799260769141236224589280688982158655413403907416331144780849266468009374901013907898688129130062807235090807283181444460418925682795783885445432122949362522909381621514539574925944403242216699942912888401713303754787406310023530193161107215802494962179699334811825950867668325772849801347742240007206170119157708250899019360129944930614931694865255748971236424429805141860111918245108880566166693340334966389277582495788860529209647952368401087782659875673798208164699082584658673911268423807586062740117850195689445556914340984762639027117743128720743156857479120738160041550692407832975544302113186831070754465915446475024589053581579166977089203181655638061900043944391583834517051502751327777889441672685108012313621513129871695671346064278316363533126510654213087926380767443154958364322107588141961475263111895185968730866893943291127795508032756582168416959819241103752323289759599057314894659508540320674308077525370814277717207769040427270648589967913765258403181028701278482598822058539503440040411196671964765597531044296665458433284028867211610475434907951408965392895998335580216242109175560488876243010146563527429927068450807753885618740704990645672450716054766409414796517444922490589138103756341255028233991952703979277191860881791945601777425240988658781633944090718065683084484093571011481531396407835581355790737421213722151259591477082695637132707717909381790297366908313654450144489349809541144571412534839198266079663336652289331262835552942935402208942792416747577832887164970406047121187461610534985715465314903725164156120819375522384894599724723752242277746562503090466922739781960071240665848773713477664718694746215711329412562664147885823813775285943907781110936484622788793959604847261701777664016352202096061080207967705204409742686672367406505936322410896227744109143350101734470532608384108297713088475477969986563895390273424714975600025834940466409083785392383136022020404546524268331541417369016201039178617597410438817259875317896661439771466871625095658795030468255298301350137605485147411933984789158779406007384948771173649470020077071898351295703807438176932623623655783111447137585428114468020739129912)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10385851615279612319558610195355156,93912542674971469777814055067905874122122952152623,769322778486994541367344505459658842075323586875627105,51628377713585842445352602770000047454495269688920265482180195,3464762926782958611970787719814025697901466498528899293794611777377893,3050387024349290319090063021670,2466271568626570575564973413991,6302292201365459282886603344216424804839402758943825860203,51628990804599505805976868009746883702513311298434203240502897,422944692965566190644345543892907283079752043609022091312166737525,630274048386891338086205759363072087956803476134766221748678629001,5709671412662073875523514545575574218505492108,51629113452142761069606589531971965588045073918480943972488846,3070166259093691409269766526611,36158356792969037354646,2476113429296366249257584203415,36159095574643086366362,36601619197035313534623,284125314881608709078587042,67797524626382444011397843746247808676,2139393735511203366364064126629,264782501767774641478080167,2268154009510857614275298367145,3070196483124643542324197758635,10385792160306032874741118528526002,27585225986602111447124855753578164,307094018911426702230722229,3464754695844987279223363152029668119743268809353409205922767461291703,226094366260204621716723385,1260165177169609706096111527340017896493736958324053691,2297850062753611581562071127742,10385851600772502340019491095221954,2268149173217337386396398393027,2268149173217337386396398687940,4159633292952730481638819894981,10304702158946406833337084407158470,1911609144309572031850236909255,124237987965778539388902918551259350146551768717017,754365772113332403470167184837809560705325330653910836,222468326869541575619483445,25962752021863400093087526690985782,1911606725867474862646596966200,27585225980556892053241351174395707,1862054061462415769924861597501,37192960029470452225855,35422018535405181605697,29518339688731844581186,51628794684085314006214050198036137192555109893737947141117763,275660471844029208750069572,769326068248444532224258252837672912434095567221954374,35126834603619243169607,6302379018949095141805002190739585256381434280904127551304,51628377713585842445352602769999958316767812043467326871705417,308303831273890294772242250,454574999820961199659194187,233347625940143951204357964,411053227052551430178740047,3367328694677325181649181906768,2387033729835088219379450681169,51628377713585842445401610742564294119750855271043032673556306,3783298311641415384663353431891,3050424504739029172934121658196,3763488853161210071018967537493,20528274684314353165447461222389590,19797969280835568923860868998010711,33831970449157917228006705197619032,33832128924828120053757393903425369,20608176124192823071773857920718682,10304672454430092956103678298134363,85080409565416877166995646704291878748,253907698650631607918955630976775788381,80427462463830570631743914838069909342,1881862311311949374133654460255,51628377713585842445374385494430049498061874517649819587450721,2476109802076023411418449385314,276871612173775768615229284,1862087911680566927916634642277,2337514925536680037839022495594,28383405286197628613111431275544259667294023303681013390606452501928875884,4090308651047897095822405212013,281713808976379604833343343,461847149182795861154797425,3464762922363143275650177131806919957418204303100391495611715633420146,3070244840157428127491186431859,307104350925728376260302709,51629113452142761649627436446595849544430972972373953775802230,430393531643407235837728632,1862074615858022673997233526650,51628377713585842445352602770162326549245443994927904450811771,210375526448060995361052541,34536502762275232356222,3733781915305984529824146790271,2505892903733876423708277282688,299839283726515937513871234,3464741532812815929417001118599310404827853736882432810769545665320836,422941679662461125155581754561757299225514626956518127691520939910,2337464144601003531920529037191,1065605694123323202886403400936096342299163153603368843,31288920899224704030605,2525695110135119790055116445582,6302379017852745890004670246875687192612695640917822281616,51628377713585842445374385494430029688602066146762855764334482,265992165457110434103039892,6302340103179265628917365848715063266175996726523333056405,3464748112821882185509259105631287051364171611246796612686274601818008,31803828511904716340441233947301785,308308849382854663074551706,10385792183276066169276841876658077,2525681805457057358504417728416,18199259295180862886298241711057086235334219683,2337458098201018027696659273637,1197934844983480790348695737090046016690089,2218597719509165467968665032640,6302379014197608965354184557830576267024066932962504349654,51628623005666408811112817738438311083101603652589909427230681,51629088932213011089156857621230878418264672986775617910740980,127827493529710956726843806275695009721148498913556305349941884266893130180046768798308351]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 14809155259210273061700339766677855481175707150685740456484221417498053310332464578634064290822826701343402120818678872320883949121805334371993267481402038023341482181242182626485797702011036361557956852095576737219506255337539459064906358099600364843855399330608478789580739372462875201020701771971752759986648434561791289787477243269115679520508340190149045562532018915943226303071232582260111561721293014995231829802633767543238537311593972065876918105326191926642585783925301511267776215554081303652769504465121310805418372362503948614053302414978974758644991937031099759358219201866533287772743765561227985902372391334271378676715179612163984729456780468332775666943186416531753582135085142796446194752363352805575054222177644933714915423825900561022919777513495523281733992620151619651303257766484103295330686899293090363035934874167049699384438382252036672439315660697568456344270282572058326830299779308746329813557103479731409261963514905131308153199762043961433294498026552282946472392292022030340959855988296870448691782907751966193653714253668410452685059753464284358168887623016910757116209807620351216460024301640081971323275859141745987342903779095221742047097151325875699972807528849114577901852024831355969397502875459770146381462194666132337555078697068214359020182667770656412468642165148447497577357679181983336275610705778136237357703304402315738836674648246347478780202087680821571088588440163311382504959025242750739580613312972690923439087541676455150193427940224467352900106060079696506576366339962119877614303558814733954058257999195996140754203283808955575357589299077903327418881315414988579755532715578521295358931598470177038229483788689999377747466188402171454347801942863765668787163016564480350689920394576031969561145069152710961595819415847873043466440541035074865016513232760273918530591114867213830524508696414937550951070828187893643737111806658040634871648834826291550916105815103853636240031688727905292546336765346040648648400542257410580293514875021835108025779157882578682607681066301780878876570878711272089048166853450889266810078608556432826272553675781340110104795415466358170037291506027243329227286968836814102116753628317490895927536326579746301518435509914802832369283398066965876160627039782645058303123086034303212065221514874835138283751860852877117628365722625053898449864967198813441687039657714250942726967421717083368159254782173258287728653075051426191706695877379701523091183421111155827274872751809176462565935968123699361201829881580510523980870318043629063906115477890756943637076373072680849015808664391305527146731437418063660780427649407282817070507587915419076048315656067553107967858664211695956260031910768380970064450490332446591951924054699184058764366977844259856766503063343624702828771071723310771657826415915575978749339646009414724810114198163808485013493991175859208354406191483272774997648049542169509290198233829938952618965163358660887039743392923782576796916059468786883148595733615697530962676910321752052050189813892045865945803991182042104649168401956377123274932042434536446493020840078405360671177668770944110557271291955157009210360506237744265751340618955077403932369417674076859572889779231107837902621611340054128090772576426912300719515329152838386033632223206557512651812318807663134277515531357650984)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51628377713585842445363496458445170742527860800066644176410694,93912765595281257709178098407695565120959484926069,32322569069099636365430,249913038346299138246847882733287086199,3050483746679000834445918476408,6302292201365459282881286188775045256655926721248425810041,34481364113432920647118142201960571,307103760629918017554520189,3070244840157428127491991738494,227305653569578170133158015,1822452069906255648387078723713,3464762926782664366838438019573451820421333960425871998705092120680579,25962752060549764262578407898847372,3793203037191682791815397775520,3080149578991026745310465464541,769331914433481477880996273759676413841736768725326046,154868611426354835881235007183481542880,3486301506421700763513730373857,10385792160302638583755159471167801,6302382007354300448876192371266727022710432303679303719278,28383405259861319304802766171743486558300041654526859644796909717533628785,1911609144309427916661892880824,305895130102515090966092219,11463802732333459576475353945603639886821562812,10385792160301605530045040577780157,696982703574227486886433140666165929941438,769333376827148616725139403105937861156820261765781951,1862070986719092325310701672896,422939670229698216295138701518145009861435041824530450214051781061,51628696580425455763297601851977227273543777858837682400401862,3367314186239072009213235206599,1862055270388235384555915581896,23285474029140240649479316111661516,3723878398533872686337485445582,285341177433676756256201167,45749042318667342387665,3525789855851890215112350800340,2466271568626570575566047320533,2188925845225471603442989668822,3464748112821882185509259105631289710550359651878497997951209932462551,28383000809649465368498954470120738517716794357617766185281659287531297240,28383000809649465368498954470120738512399395428287769710764567517963885017,78143664694294767607510786696075769748767555831906399236004314,80554071760683253020823729834587513652550860322580588488956379,81357540782812748158594710880758094953811961819471984906607068,81960142549409869511922946665386030993837645576296093978073565,79549735483021384098610003526874287090054341085621904725121502,80554071760683253020823729834587513716630717956736150247184863,81357540782812748158594710880758095017891819453627546664835552,78143664694294767607510786696075769812847413466061960994232801,82161009804942243296365691926928676255073063316363381324257762,79750602738553757883052748788416932351289758825689192071305699,81960142549409869511922946665386149844546701831381272529082852,25560142364285994745143258017866643044492565980479736311431038358000146571735662270950,232513542632648420298743435019229090018808400223551519140249430137778723330535,28383000809649465368498954470120760298446733328863340844196317838029494760,82161009804942243296365691926928676313102831003624658555836905,45169180348123860853196642395392750225962250502120178341562938846175500779,28383000809649465368498954470120760306423074958299242373171404378090969580,12783594567984330355099664702803827865833529771284540640130011219116678915778414766396006941792749,28383000809649465368498954470120738517052586067361474086854918328448850414,47820866525123183743770706839465895650836699615718379894969780791241021951]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1710327614685767345740503465891117019848714393063964235558790666531759463601535578481634454373681183279177262927003603291890288445716259685091453725722763619595949063705171411411906436288752691336884873116174446802442875994641045271840928103757039339281299286624385669891112545753336058930990659810899962057103548243750007758395884329991321893008925953225877600913157859325386571079284686680532451319372370035045604756296502081973330423808375397669201651758611474100591685221103195610394524936922853460301688599366670077642440021972218940975379073522905394754496445667236621637862767306126504439452955083899077514728564304099647063795164153941943658297797254667725181129845656808044656037354101309936450553870763934639597187398851065598953981404170510020140053309807547779387011703970349402569305366398344493886353036946335931029243496471106182262124370938489082444040352804075079855956292012542882337638579796904306716953746072678292362959320779424831912523103657848590967859654127880295386023581876759274795700505728413719636928496833345793136362616602556018862164057092317208950340333067302258481565145664667167162387508186036395522351597942217316375168864231749065991676006669357088722761643184204644055236349391129555041624106365961346697467273125284330535643712631991700413032360683154879797668486223768881368344589442879410831442092785809303282268318340174624427482664141893507716557607336149740509884270138066265758423281405632121071263757120553633650246923173894661968301455081244091768204402015288080190662261442296220602861282981450375189591869400025430934577405901173904192216774124474975285960899861436446285539375881177148001052677847835264959400427686618940436940935524576191475474040337547824746933162334166618924179386155525709545502956470525722594204698052072647262550421596044782549805411817563509082361988655627555425547125281100148387287831045534531985688139682921764285385519469562437678214144473921582120122929852257671162284898470222855919568378941724941028712526922167065682302272447397859639176633511665217079540844298178562644045183112168991435225839116720801862358714706883606895395386349184577863725886132755283345005657531474108930524683935068661947949712642656246073240392299039671498779395913060011133066390143022985423062864372021099653477954235052587131952703681726492967628406146295568903024228726088874351038774194737574866061542083557243226387248222824016456883620457150740657309580865173031255148059711997775139983193696409473704495356369507556578437741288259256827367398406013949769743821882689455368681717198096166382223864865224122122268746136287508575180371428880182314523229809504156097532187540929640510034153885321274645363660096842667375681223627662607515652342137447252241180590574350864384206563418181273731175638875026089614022383823589102330628995803339141759096660523443315188688493050473658806018547538734244102041682987164262294315327583061787827860068798813817732142080770018538897521779996653275577275071067433822697390441542016854170458357516037090305633732155092154867025459139857896)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [177062675881594737212113723552819890950862534578103113933794471359879632677247749716056583,29856974723800339718409384119147041,56377825827973983312423,3464738239794268521097054202912715562159319127848756924953287440472616,3525799527258447132141183703593,229719520423821942127827498,3464772795389972269418922267472397496042984340060325113575408865253932,1911606726310214734813867055680,4248764971648666695385163504193,3464771149886101521182061146237433594381940346670573005827223798028877,85080896283817785163665322033730820686,372361697218184384223156815,642511599809138600658772494793726065515091,31732093114755835894356,411052931922660649335396950,2416724952245188803124068260439,3549170796561996376,696982703330749432706229756585634296470106,3070215825937757376390993779296,45169180348123860853196642395392750223967434546729033000078948313476569699,13827638161251022980858019092080544924147718759,299847252377682208361978472,28383108710327235465107018144181933366463298238890469210887074149643459177,232513542632648420298743435019229268424779294038151963882656877575375117490794,37193104116044648716909,232516966451576220973645822250087602647699227427476553018875050962044459555517,268409573870074366037433034,31436620943808122165964,83086567542025320802420306266636720845,2179031998088632935745348803279,1208826539343171935518875293334841816455888,28558900509164714169720502517013203,225978171361483540854559363726930713309,7871981641220906821822488736040888432107445163544127840530990523468618740002253303509314297390608636348406496,232516304045699779346333534753249561786520986993615018639436603777528647523041,2466253429425947439997687831266,299849025210910246934715108,3763492480381408787072150280933,28383000809650068092904110267028174234187929540594988758788802360414444266,1911609144309572045047866596080,85080896402679373814301015759250823926,285334978318753916881771255,6302340107563904258260338980767430816251851666691888388861,28383405259865537590734718293485956788346056802645709875296188010610432766,3464721778521736830742066582993877766732141452310828222462191677610751,2466209908982101217058854050560,307092691520710050530138884,226094661426368320423238406,51628990840523216631389836900989658579071294385820758911097609,28383000857370302930560439099397085059133215839458932504905419337537821450,51628377713585842445352604764247709130983774072891124068260619,270824916932271175287970575,28383405259861319304799771188933317829007503649677646753204442743214316304,51629113404235466632234913393282691375147812253032380326353683,232513542632648420298743435019229268430215171521315705294681347899397712845588,374793864665728548914567958,1260185640645902907242815131148271986925610843676154653,6302328130556603652638184378329524807342191613689657170805,37635303532075701672824,422941679662386294079230260272682044108812511449037145487648889721,2282726176588609492609729999926279653689248699983522161234565572131463810596936570,36750166096499361028987,227303882646116099047168892,308310325320560923475385213,308310767249662008489843582,301054999191141112865397631,454574852247034997724978048,1257883702847082958498436782977,1267796893239991584389442706306,51628377713585842445374386159368575847698257065660706211634051,3644649025912980940604503006084,5513815960464338483056230761156341580074149724942951687043415644773253,83085918455395565346629861907813145479,84415795567515961472821514555293178760,2519868375346633060837203377224068103977173679377671665133219221802421735873780617,3090491791108127271884561191346882113878088163809948364719666638677426984586517386,15166183718956130856362584737223061293096377227,3090491791108127271884561191346882114056494125398193349851952384858613876634360716,6302385008913555742493996611767196888637612599940539095951,28383135660400473022381030613610628555460889589591341429945720228613069713,1904750941246655859087306219719435823047690608523143501304238716807364700803373971,2794064042660597811600219469724646185876941323619207667273107892914649575366794133,190490403264676165101190278928074897748929230331881734205587212849649373626591441580137367,1911606724244071301171686972313,307094018911567440793738138,10884026937243897532069148304969246812118621085,2268149173217337386396398951326,37487819466751490956192,37192960029470453767074,1219712915979296354785216292076574547286950,29856974723800339790458168640314279,29856974740725743986920746115439528,232513542632648420298743435019229268430222482680970428593031183192838736386986,2003731464733331161547426011440470208224172,2416735833167861145132461104050,28383216561632435846314995837966721401665309006524811809173286686819752883,3644784427818549221708360326068,1743223907391775113819480824757,286550102550648480237820854,122303742949633672072599960972804922295,307094019379952797156547514,1047162826570455565794004714797865018057054860295536641241640199045783200946721709952884677575,422941679662461129174934281011268387260847685356878265560631483365,422942282386845333612933970708939877960974535539456097565829110760,233350282631620319964339178,51629113476082521881817239317954633364827671158472242854501356,2179007819572727036320462281709,164839931349721936133076697533763984366,51629113455130434409041415082586607603007037788684793918397423,6302322144246387794324630114351490472276646951523469106160,51628990804602063523045177883976232717113437884312047146376177,28383405286198231214878028396897587903078651239656959216729121049242115058,38633489355135462109681771947596516143604762987703183350960052349273422340342418435179517101995054020602998692863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2740664685022035109926960034439917890014589536314198935345405894649432556951565978794082354761681338384065868584908959556173234674994163173771255468469499948659563203740320670922188964320363068315127646616106908776385991118581218691560006093663905981865924801894479380096936824147649380572499323287548206109988767405377414908519139173364432039828047978656700784439982424317401908071355145269096038683372193110543211798132885651990688148122026110513974851133510127118981423231454368555107988968678517060985884576900387877256870054275368447443132475195346231972542352051194264599541630819296923802356915946745806836529826595648137613190624698839333575308157456406202708688665631907383666919989162484197765278711600417252336112495534043205537916423259734141217641815008219025879917733818527500956766583203007592301841629384082260123140876933841553723289380227751908090169563933621589794293013293939869578459011420522806654379203489617651287249515737419020491021662720229770275156187268188838368923550592572622321856209265647343514629847541701429201701610778633794930174649621746106723310054427742806739431771338630223203745513994357302540541345379638265412718828678226283668626884130716999893108971207308118046918375468670545818937916217045457921285377318148832907783467288570714295062209035004098604945386723102101368126711872500308870599010954293944284611478667611774615815605479683472427688577933051169099743920367075780353050873014308622791864977559672579851492502426774826459188788328665553730283436706770653314512269736444862816286581827335453379512809653244565957275543483486103328264394094363623564055911108295445630893135970519498351404629984104799653693092455759600279076795503436510546845190078242875651540591826428355434005916532110709451321973413855039351328822341251001907170995137293649251567553669953461502979813989381456506192279552644200877841051837332295631679800982390225780050645036401894822842022424078013554482806893062371136695599185126430728831580503724024618599513595521064393891583961833328275935994571485692703188422208173370498314405078545859281491695199464934193713068843987182550470883442417850244995997499071443593743508019869312060231587463490914874326506879606855059092923900377898002804362510066604217621193534780429295573827641568393303923112551205961808283520463702727327165057682000221939082104081771039950911379533436435360648679834319306420743446778387420160913992189067187173536723991158721350585373953737120145265941824518400842412649024018119681667399895245648094673399435443556413739401386338522389142553656176689917949449932144605954900874249010412582879465649092333611563465175849297768437859997415565282299628035935363269980206101640770120098102941422879339731309423103274131964470581175307587113547853109987892399407490102268558081338903651516986130946528037995123263877769128899113566424404559126311346184939171676557735160843322260885620529578203263788710904168868954724296959353011406162717877941381176301272265176741716737251292637908411662343595573162799470723892690128342763384369467506852896067078727242836306767976494992307440337184708679002396165950863675301529143729666337140719117046477467957805090071728842160780898493760867805443225983958950263818284102626587571291001696985825845864813065750454115081331339994916343011896425926914921676773352432928597132071145397012557550747163748325531068671018260907980)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15165187380162533725189021808846531077207792671,36602375751213432478752,28383000809649465368498954470120760306423642905391898021610210070735559777,422941679662419220980725411341922681254612097050946455726269537379,696982703330828668123036808334367241247845,222468326869541549580262502,10304672444757948457363901308771431,127825671869993818502293197225505736814620847653726786887650905976910196318622275869023355,769322778486994541368074711833979259870257160704629944,1911609144309572031849968475321,6302331123713072036151403083048916173002835004401397406906,3464748115433646906003195387821650122467248939284134474102411711880382,299840464822610166902299863,232516304018739832679182894958582546699496702804929195248957064694260653497565,15603942068597680293820316235290208624519724162503464252963536747250837745828294434015,147559724025512351499067132704340122859,84416120086088964778787533428788534525,422944692990071142194528171699959864504834494991598747223672102316,127827372053622356364232812944581658388480458255591594192049380069697993737054324878876085,36601619159651918192056,3464771153100370021347415441961467475491555016746379893823805603585466,33797804220431612353979,11463955215391910327831614854789730917100756413,232515310072892911238989222848212188221003626905766432303833757613809972157939,21238995468216390085681376237450059872282586550120060113811091512489143809711620047437621075995544375105465398232457323879935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3419947201171867977828356832983586181618794880197692537710746225367446213297651034133347482249140189092109108384817292976436953012430938384565324237310627190728832849427202499169859289285823966865820603189797674033241075414604146216519039395731980362910642053778792634185279101777603780035528176538033009490934135535269566694909709384805801073112950810453992481243800481390313392230302520534239350382050241451909402541188313166943185455955711020180851100086227845808011264013081321124025382967098391189621459410070688787224833854814062833818657629750053115426922249980008449030350692994059842241980258071333582682491850984792966789761494227462416804205768932138511453366961431459615839667174063962971405308559093828731864975279050211543458151142204279816717670808307719492173874069250756118760089009671781824614786702565560181428367446417881151559778012183296917790953657503280157383055784951570836472605918204030459317508551067546144393314137503370233804642731728672849508462432938535373078004236615498926491180870487147065751433386346348035177981300549315468120784089789238959566496323191193783466972475273695775626022021613870359989754473646734881535342362911317933980750563535509006286662974719629475318770671674085501912450231361032226596427086502997392054036688624970714845539380348907600859039729074254063124484589608894230748472068022848910935225712817517530391820526791373473815670992913876753422709246128895989606870751620405207183789278653777953773557959200859041308125648558117504204204700776207162855777804603677523696897930407207313450706718723393118551379792740877509431331685798003654299149913307447671254763717440372650012880586349201213469300354355262819797088707472358715103419787960171559050180979676331495246696255606929238244458400386477797365473013008946225587998979667942532738236831337328724028002048704081280696277334872550232166793891573968782299350106944037679091204965433113620710587196639014794246597433825603691172249714697011999064660870535578605710528464744847510602902438297356853839693948058391298817541558859488770172229055882606800959909787236024685607722527931198947480935668803136527907988294009228956579841290301410277638243946012441395597210782587399052659226949585131274692548207818557671933305191415065174877942815373667558214184688397817607481868636914635818355073623613467984746893116405746289067926943780592187580869244683639637699510434630473761658848971754087477492617825235097759654893104351335652803775875813627794484533872419198260162367819163317146802748268110297445435285205903928737257608118744795699147369279927112171941646760757660936173488455676133106338049225475447417371733639972580222003064270730920662404091856427395923414110635580779141482920438790277571829544692086003384787813394498716282697252266905059160328886388644452023448112477257100820325964097997868602030681930984559828981711938735134317365540708508758328478841761984441511861)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2456293086350975039905994546718,210378477620868030871772708,270824768637654675441983015,253903155925727317498930467992174468652,15416493386689754300513593473179185,3783299521305176819833069084210,42186938442733811283746445727762521499024711268500706318037935420387761717,2109692848188682590625582423607,308304569143664237196779064,2139382855178826843498389610043,51628990804592197227294544298843096781723158100724603797511756,10304702155318891306556471733886562,1911605516941655248017153760868,2416739461273719729719708130926,2545510602617765359977329204851,307103759801255671084260986,769322778486994541368074672207808448601280213113249413,51628377713585842445352602769999958320394294012000519550672518,299840464822401258619281032,2030458638093624928917679939216,3464748112821612457314600649425703934892088900463465337108434817261226,3464771155711325491405766108495911505339769899801575670490517365726905,51629113491048298648085685200522625328671623147543728370359995,422945697718667662525117933162681346692477936825056657122436456124,76740315904967890769306413286409849705723069106906757271625407,37488324078818039471810,422939670229695221312819225409793568134374782366191089525846318794,3723877189607710771740029984459,6302373027886902457975832163435054753803831717618678898444,16876995224698504949186386939387661,1197922217236242614621515755420063846768400,51628377713585842445368940976315905747062352283573117775126289,168167626293144642125332160143993216786,25317308752757778611278325279513703182623900594620908160310595496220738192935179460382,2466271569954772120498770583327,6302292201365459282879956068303666979013085608406716194594,6302331127367093814644292936326040079585911507884761816867,295009337021345648611598116,422945898463368464307347579593767252488942674762794054864743046980,37634745028551598251847,227305653569562776970370888,6302322144247146128555725659963293126121361213324686401354,308303831273901293109583692,143573987109859426045422723119135858526,114321883860980586859363558275951435616,31584104822205691109217,51628623005671524066838028056899993200134866835169516530835298,422940675326189456905097242320303256957043275367839696174877908838,16414399375718224088767525013368191553218420585,51628377713585842445412501107533740130875222173463320643116909,3464769506993014774124886503583777002736171067461208395190031086919535,2179031998089119331102979891056,16772011610451488073078474793501454906436493170,10385792145795528748373012304928627,17083372730348448375021613381320270106566729594,1742360045062593073081029545318426418225019,28383000809649465368498954470700677696865304525766714810032372711433838461,20852822896542975549090824159895422,25317308752757778611278325882409795724731239699621106698195041344479035295832461844383,25317308752757778611278325882409795724731239699623101270325751470954037912668000657339,2505855422015377411451396956092,1548324409729133065781186941388833741263292160589901480523991689264241968016282397700702543816,282305607541727542081199524001219541021681530426728512618876406913413141262080779586975017860167038893957298654980218341296381926,34460135021539165144236161760203449368580544279523531127924866158637816643168982860537966375047936616840216064614063503712255]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5100518713709571731084947765545040069670179104544324339431364037481707518648439800717561131477045654704884933212411740533253364540218904454060809240039972873775637482533428282743219483957669489285265814138303922410989806654872933294591422985996804790343611242122216245844455254258302346179921307331167083391417779686997680088564744112054470312272906922519856889088479913555568120518799964535997979055723446803917594563726432875882612852116480767769498897551028787018477824919951767582572357471846664443839928114906535866686126266214975664016982220807890478170940661564679582911237161778793540722003519890905424357428691121197826159768304509705377516236785218287061250430429720867813456682460380373271947819104482590167048178434078012389121337599701519168501882667197701209650108481820216666243986416027343538661502084685844295632727989605486075085441782209479570548516519562158907447345169178218563976213864822823297614880297000446637437360858817126945450889671616165571138031227671527453731557827513128351701602441529938638888593037756630656634897592956944140724976725440289648653710296114799009066694697785016603575139288907000539453440643147779691842495995741598349195823879151575688549254540190409410789773945022990881580868946641165436511411448999779206930953348107363944038777737558231009480613264147905888304188551852833085943783427243100759407875522812761704628290502625289726688142959452879704036062439100126972688033908885040766659396219937931663947135228347616832268331924900117439415366500128562701039882387540897832903208186987334657854679051578497018053613421740281846467733697631873803053378644758591347265473401182602950619923404514298928499797794403205434177956214913017500052983728535639729397493195273023426579524655966137860460300158073585836000639463768430570814891307944170735481223464802777390570045629844103387047904115730470353519991827940931508737377040726050951223603427991549534959809372073440568619497459683031076663239008287800107818959360576680561087477155319979757925405349896868397708591330509590586332764011514524738752878423174274840948203856603117953173199314678063849644305643643601371953218942776014232351219289197186512124835686035660723324678987151663813377872208456898421093300879153698669345225683377482056455381074674298421585263373495766864551254577807972208146335719327754483750807101251988041889539297971352939330700985447877896107858259039342573137338137721295212071650797764080126698723189367164191552581516873285311138546391560005398319736535831919760894473695722848551221414312673930946688449110361393118236957095646092715133508870301135354140005567946113967201020984691520109406964819678800402329885806835455614714335448971637680837933721903108080366020153792969481755161400643314801829446511742036094088709429256324581306770572437266769066546596968694245879167065973377201622509701509838927147970178869680463336509252755787634841332585006364446588092398113763484959287674143331192499080159401112790601071153748951154852669063137983855367919940526104326404154401429189531941561119804566929878471339443671950573212750607322996867522754447255404512570940)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [42186938442739637194292633596345631917419508313196491860433985550568267996,9367714343872432727684770768712434455322859831321486041313,22717259503954093588206726867984610,3464728366766924593860801406940203031657380082199882778361468841894184,28383000854083311234591455435148840979577426891858524638296337431385219375,45941488412604759493759595821079649879255278760937611205645312758109184416,3464769507595592020790796374824949973704845911444413658441251670073770,343786147978063013827491517613480025374702472528077868879061927306466034065864,1047149895133939959253038883106234626063677227925639979336643024005964281577704510212791345663]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19873894432030540802520250438528444511267994052191277195675520032982035439543948080281297835949845397941053591883392648895679495687733593261128852646756504598705304695713752740973269782368833466478415376756576122253236449327156107348066170539185021047379317146933462153836611866991717386661685308709903188877297644565018437956898390203658656533508968166132866888912523590409343313500814626611329552187176575600349261159970483422194909596905704094295739420425440832720663304211529214031354302538549631057143018766516382223944022314461532530640200798595643549381945919069235202449581238024737225275537397218071792134372339482357172530746083685624908038430540514337065072572260892698474573741975824895209396464596852559685040058148400433137106574754775977085680782942307874923320032345193044621144391053138766054733413853589370060185063517290851514264677917836835888646623310499910666342165449085230601294599966869267921434765981490977915084023746376718822106994129266594331206500572845734614376550722327210940407835619826650082126770937308184750498511742207196082595764232319258285116039317993054803821150843962738372161632285729697478436533547129125119789404897735207841515298198238830234849727432784383205604373849770471621875412508975240597783122352205824928454841006708942955839450838477838837309817979787575248380518110957862280647412631202296855197067649173142682060455260848094366881374253490660213379529704200153206764632036865075217373407775650921837891402594112664496622370154865897135511374570244893689325263383416805597223262186457165928291690805512036642588424007238023531819472143984880639649090145452627791335119660789197494396180718898997091085690253943507468456205206050470419987425169827586371133999152553004581968650985595857320163922117551915344078208207140119373688968726974702238688679892721511003216909445677792787576383385900646690982907111052097868073197680887382961151312808962832334429863329669532451537737975017989389101222408380919068621289797621926359259581227765523299869402607851614569966898553979045491660197841025720539765122814410600283493675180725255904635829897692853924610454918322420312160004675548760369174815152205986754539405764638584456704885820847147298392219343703560846816587280908244331316747000262588393407458387534151906914951200710204943444449600026619841700405807088819303262934705752230950060014538271943942942354815561961248939773136828375993729410525573455420482684955128742810175720323621328409430207257961942291578810206337526260522772513295606512818913423294119185754691079053937801637317766284422649932200479998819472776480136169315687308786066098411558627013553501538563028939210738331544729937656567296088505597991513790928857803243402163876343196876260003485500126701699534028943938128073853756)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3464721783945716703441339774798442502389822618635369100344562048967194,3090491791108127271884561191346887595535127774025005191664867356673237377259610776,51628475886090466288638141211397465179822477201781063058465688,207956493658729490024899481,51628475886090466288638141211397465179828380610244612852032504,28383270460132604062454362614722090498323728139036681686426866538578846719]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 905622661826652786084622080740290481660146999610315813527861449229210972869337727336747681089309019055358982282961714077791354082641454983725410843711348181278575623304890907714806034079442929498727245953726193193122827175206441252253778768562624484727608718259526337163671985274880926416334928206032947570942559896288789651374940831684696105469506947087715843791332186671893765878362175964437413677767563308076169764048480260175987166275178709814544674284188709333852062160025465556015144472946702278068815845052510360838863358170167984916676129686285330545868092227455428392309446656034424158028526322776800006876811554825099641343995723778181685815561902438690554546981516967090629183498199217470575748918448836551824295895170244531485948962734030147007853456788364037498183336156691595582786733592163223668534191949236643221163311378928312324087359445909190665998166973320942472671051360239893008484737699229867757069693624583161546346992441879919475497742273939597316417474796769963773806055050413033372663616394611253082743330177988838909338196164623200004848359412247967431172291458159266467701892424645146018532708428524238007375183404128649191607279820887640060554443426889004879126017120840589749266470538025449380361150120579860388793567116943901197943038501319356331172977871280869432824821226309928399625632211189797780211116544116545319312638661522872296377870537922387439640790996541805834967193889867986684607650041141072553181752091745233397670397617396789477055084561915900146353037838477736223105711638488806117509331526993875764981927232721021865295834869698412452140125679262669442887474710557564095173922370190846321796250798982391856806594522066827676834207401528347922589364977014701008132538438790932146695968399940257050844527133881473642456624315329376111142495020965871676787878929123166687667294557779623587197695462776849797136541644458928519882259769437781141598305109011254469906710868973891387883949196641126017200781729979688111360705427061581394259537739678149284720717670840231524665807751188348151617456529266959744881477652142457166068185839862460456486390429005458898717662885034419148635875506927241821101986377745421664343762653821015037082239435450649806070278107449446755503443379922582205319988666369265795028134232344846107348900236327822996807858583570262254952307956703245073894016881056714670706361021011160276460132232667391113284815084652335432785893811084208941183647012697127512719871585203225298111055278667088470466850426600670796027145045838411406635377591885131864355587240201020356309068963761227621416781464648094742549169807666526550405210485914082471513480073451847348899054544160623306085587917689173566894415084168013687698184412350609379974950523156025969227854733632375419348295367731668798013474592)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302304185313777623124773097094417136208798409577309938723,1257898209957062497617536918564,51628377773451142030589339651781451433985343527900800500507703,3774815473071809683008896700053179011029336889379543618880146372961361,28383405259865336723470204626675519670667438656576888530503956491465532519,232513542902257761002248865800654460401533269561330756905003545327520376562796,12133042815827785082950561706269047261133055169,6302292201365459282887267958214318473324645350074089743852,1904777179919918100415742297980486156375120737335236951299901631190502360869119469,422945496262933842458832168811138021387848529837127578793937348095]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5097821023294222030126619590388104918068177404914769092880621193142194512123015524755178899401228238952924817059910571746642068130763691573564791768069078671449538634235432920432492867911384056840623047835710600445727177242145679966095248993330561853611590968671331683104538000762411762511383281362946270903530119230954137362916608043634992408333523844053153618451388782544838840805034270202547854157994799651569728772207613977684409796990401280469670028426403399379337452607471507606420729217246516562895069209302217835195583518276168321601584876225779428355074506519711250544368786440273154450152584336052199736499868746159074142320999923489306429006565200294971169882687397569252531470989935808852946364884506981257882057341894229987152112733023475490333627352964751222543898656003672317003491268368950844231969255075000264017413924607710297265842645251403411571498389720719559336790872519852012378694220479093234017057157882410296641851968805968436632223193266827862860061568948901655669366855893538822691974538377033763719722457232043719684013374264684754647012975217225482470213273499489328860118753713520348644431127278651534102086217708652256954601823656057656532736114467232173286580027519941936295092518477193609294776501613020666480225879894366921194541856047318881281387551281119769482776556946151685692003489943041482844892373248970770198317871751298659690422031115335251582877495560622650577000563700376215811492814200261100716553350890387162214095027573552692047060769089977194352653734880742008718547190856745568899929734882655760066454769670819047555877395523053233789334840973192412640850619828603511664113393984995421626176938241175182689182166593285647945653484739308298947034202231556690807710403178159872414993261910501999970888369260872509171886535025364541785782520517693708181153807927242699002460143568312052250668222238582115270590764952950485419636705535946038335675653377832744757647468143375017307765516971693757789900843833429571545863870985588300870125116130232442257161471037035609748400293756236915804182452471761275170067426036060022093982926064950553589332757907135662542819560973202200242022391127313863164520718048498039773010787927637232439846292535009477466686810931753235152272675980557230099796658387492827036883209918076755096904539855949326110647186081869841389814584391088975640627698125322594426241760546110195103399055864350764095305642370610545241338389361837621609882705622952939968140703084904291771995794550078287390912040216101130455200406646564242488336391256329909946708758627200086925786453025787039434680044040606533858301007390027465122200080853834535805020540844182061999661225000125763399050007529681836047970126795153022304457750603097570781516034162869641840185373250997720978253281664906916117190610090088149751441320313433892456065179846160)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769322778486994541368074701930458649646544303930222211,2416735833167969238120587765381,85080409565408413800796561580231370376,769333375756544063153587051480484269452195494815344265,769333375756544063153587051480484269452195494815344267,769322778486994541368074672207808448601271414604179084,769322778486994541368074672207808448601271414604179243,769322778487005433727048499928570887521228942768088879,769322778486994541368074672205384102627244507639555888,3723878398533530386368936191793,769333375756544063153587051480484269452195494815344573,51628696580425455183478226690181094918257301994538996386244543,3464741530803383166504121323068822595071981097101132106115288065648576,3464741530803383166504121323068822595071981088636142611618859343685569,422941880529641827549408627079430517158941677886593712744488511426,3464721778521687787889776555079744472782243904285360056795437471115203,6302292201365459282887267714785795192876566167056175867844,6302307178469130876813949578211239142510295079812880148421,6302292201365459282887268363921944966427767843135195195334,6302292201365459282887268363862509335661346783313823803335,6302325137401250398949008465110275436527885154827053049800,6302292201365459282887268363921944966427767843135195195337,51628696565448350976633744813288245185934444139551342168647626,51628696598386215027475342921879408127073177454483402617268171,769322778487005433727048499928570887521228942768089036,769322778487005433727048499928570887521228942768089037,769322778486994541368074751448060221061755299895191502,6302292205750231831046278311011039498602089301229740238799,6302292201365459282887267714706540430452495445468554471376,6302292201365459282887268201623054055957272282760412932049,6302292201365459282887267877084686103347061727430958131154,51628647525591043268190277346507914751249094651383971619022803,6302292201365459282887267714706545267336365524702664599508,51628377749505899159931111923802435577388151985688762444425173,6302292201365459282887267714785787935779873617128893720534,51628500406019120142859874944706471062704386546312537756149719,422939670229698216295138739633093175035619318742804163860637165528,232513542632648420299013190168362734134629069332800685352732348656522648233945,422941679662467111466243633225794618601444367586274588636766021594,422939670891787175782683513500597765212510382866569226078251132891,5500252059768960213333383896928402487171698282797550216643993127888860,5244132566431029135284047253601715995772145410783414778073508830521309,51628377713585842445412497118876098063022004646669142027675614,51628672045519697122412011080060329343110774887052382297139167,51628721118314868881697076655431842532020115354309357554903008,422939670229695221312819225406470173596642226323443711649206511585,232513542632648420299013190168362734156417775613401366828920130280034558814178,422941880529641826818613179699663252791531177554566499901900072931,3464730012271776172171814853641471783886635701556001182534919303473124,3464721783945226289902120325667646207585939517323220545899172252100581,422939670229698216295138739633093175025715798428521121661444171750,422942081396897359192397622444924065220593157732354913398523439079,422942081396897359192397622444924633177579660517524326789789525992,422939670229695221312819181850326802068325621937709582346733496297,422942282386845333612933954371398013732339530466370164747075332074,422941880652334267038488022217246280687082855773640987506069743596,28383216540236858863691850593509947603970403458367187587378655383602341869,370025925411830668109386894507077074794852736573519659526045478699172106938350,51628672045519697122412011079573501986557311756933171961407471,422945697007496941554919164178573977019372798321576133778472183792,51628377713585842445412497119525174785624761101149004738340849,422939670229698216295138739629770105046157029798414409158318368754,3464743177313036972957155088047635480256372719781424332554666369099763,51628623005666408811107369897335317417792538598750781896402932,51629137924164120352624952017800031379512929825159234159126517,6302364048420842696908302719995440120614732610931510224886,851173274933840268890444405294333583665264571239306187778141655775956848185379736761916014405776325978111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1822596762256957634385419832176769201739107439954074209096953398330396380406697063629131472702986365152382961177535487043383788452796326941503717484436903740793505558855574356470956062248443729775701014981173779381987447527781310360682187376856313187881958274102871291269480840033188087158249486080846874763968394009282573626512053195573049712545544606562574144622451941458317333774641137926051130967878301914042059768341805836602674949216683582895644969544374642085182636277543649101152413135582171716381257619388066562342012830936539525275856804590335131788342422806856075726135120777006072640299710971392161774693264257962562881752005842372882611293300505334657356520665009022501632658617020368510660797606794890667440588092615004243174011992328414046268309460030083513501739593300410684448201121048063271984452117090757551553454956580383729520463463857869314827842196308247029789328382447097417027904100938908023066784972931583120284739929251328946211352623419957023406384084167089463408981437101036624385806313469525078031359552475252643792144207500774258823231386134180762490987013398011420164793577218941898985666069737273216747700052132715487904502566010771413991860089703329762581575547960673951876414246356495333599850429140846425159808489007163970820652867911760312722733149501584423603564397803494905822683233931421430452296506726868089348994570012728351191413980711752516679215934932248613259045609036861084843484501609747227283392691599625521730263095528497015206852221864255696755080153039171140456470344503925340764272878561528371685243097952413188200033344601466197460744487319342135673802580137304349192428230264402796377619868044381755805538154155860791195958836717942329451839825958187599824292363206253238045920758490997054958145844252806041371575119082696194217302058453143760624703886987800851819945826768343599139759835460222414659268737701169396435239170917106032176332457544758941943527157488575076246882415967567039165489976282903387335365792537737565480466037721353660075288212365661671364676492867076339960484016109868615335549617332479818253485758577315684217553973783763164655828934278754502905266081823770981612191228869330138445883308450994646215535146253483878947350621473485684837862493336168805360364091805627611359179804125403521625553227651456817263673159290705939682741470546765178922665542589427251945578948859898378390288618802034633031521630040278359982794058362250710336011448391817916649538873573820807838313558165767724332155274902217733608783618629889346404867512795459857297898958877085512645803468375655474880349721662332255707132654757389784743678553661498927297588267534498510460510447079444116285661215958598794269386779723845980386374733194959901170116580227254365238477296527467568552386511654497146260677747014452003489496850009071646865808268599356200932773469406762965287283839270509929636854311386641708183981422315167495123857303264480645542567263582438097222592799557816015839147192340546121216698544269822622786815187943946671875151914082530151171511485418252007817569672970492753294330589647375032451712106778694219306151700218985484429)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3723878398533818651929459992681,28383000809649465368531883565473966569168587505595053356713635280322701418,232513542632648420299013190168362734134619762870660329638774184767160838137963,671417487764765651041672838980517881734826450536702201005260154988,640152901175662736240728424511928222140154469089664183601636583533,651671433076911178535813208789829675675038456442745569114519251054,671417487764765651041672838980517881853681995886639637052226021487,1904750941246655859089516053859227518030963008394418855790697896564802504926931057,28383000809649465368531883565473966571828341749682783741513409783575881842,1450497440822024087241635771644161506316890806963389906042886382731349738933580484066983159923,3090491791108127271884561461102031248191351577639337945747395151202223960189872247,6302292201365637716072774541461590467565628330701569271943,279812878904908067903166835543838959754,3367323858974046723131675650189,1904750941246655859089516053859227518209374425136062571672252281880884517836957838,51628377713585842445412498449077689084295653346561359931713690,51628377713585842445412497784463760569686230949619650478221467,276876482906941517497280668,3644649025913052998198540937373,422945697399908590025013061517834097084985056417289762698247284894,232513542632650066807955861825235036311858731846203631732428867753323172669602,84415876746694950045612314105944189091,15603719710692604797661315513214833738827396468565718841332092322333848220602139977892,422942884865952415223298230670540176099072743138403622448090327259,422944692965566190644345543892908175555292205853557521674677790986,6302292201365593114582378372661135787914491783169023682893,51628377713585842445412497119281785870383745267405616235948479,28383000809649465368531883565473966569168587505595053356713613287674227137,422944893857326678587709769609048138112552339744627106593797188036,51628524925955447460556865430306580769175025140447807691565512,51628990873446097569697984684164714035516431302563137842325962,3572615873067689468014692318206498894006642460213856992416325966277069,36454243479822439197136,51628623005671524557487092855679507206081239203958175422491089,1862087911828140880508190337490,28383000854079293766878169707869406739187028188911446160865069948728519123,51628377713585842445412497119281785870385073432978923323664852,422941679662470113757141818877787861878172912080463502434800773589,422939670891751256091567422566851343669734064881776871280978700758,307104349664727077663746520,642526221317092234733374724950148107413977,64475022564176752030557602448761727452,302259497341767511475595743,143573987278232572819075323381236410849,127827372083267845528206941790508022816457997186897077490682894551890699913590699113851368,28383337859999271939053848916750594244812483459862886330789002215358212592,3464721783945716703440974176370768090998552548111917584687256351025653,422940675326108633306701970607861261197850849850883308082076854776,301058541308287835116972537,310731423460417652223683068,232516856212354298994606133091235557023436609290890912839938791752895082801662,162184639849861993145485367908592921087]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 149733789511277058920103008757665711838458463364175745490860339696732308245450287433475580494886726409008731510270703411130000543286713474550302500428157552965357268511083434791836823304315251650025730684953591033014438365669113241924371439003239437485552022998972133266750217011997217317005928853507453014704921199517319912815726480935939564830337798952556079178295439502053067170666742237812800460473820093746261369588358434634792307836766997573105908105354749388841460270680762628145946213010800265072521427483046576939146503351164464676845231402117733118530143694360538488826807345171426205340464350624206851412907171741278857174943150796657690272278972602879347253208010359691728488209806896759674405989281395154968935975028785573697274190413037681953043478545656493538363468503622941258751780235995250053874820181027924777241891965683861298980138671483920187313101215603302861927702147541960238651984290709467451733346296853259488750850873723533906638512392735506700315020199329698800382076960836885475066383563848229546805172027639058649130497547216318279830129382798140412700809831077800131704447409097874215010714885582240828300864252907005776374914015216732852251127773831341542523608443689527943454796911187895894693009572247880375537607581407544443581897467959786234084909027505334918947129047055239190075754313398950311846615005311278332311900992486651811858131034402672098274250878577731332134332902535206942671300166675117427276425193746933646051471605235305501411584345098598723065455129067523055227561159687344010723898481002730696131103789895945077192795003590606781833355959195437731989424242037922305347479516493565933134845219765401829016288196535011536194566222884586267463631813673057200662695673133052529065738712784113718527284630127570255631052907630187150487156945545725325351299009930202099263728826686099417634419919305164562232313948242444289821322642926191447617373573135526345663458365891232151177613137464268948155387411200323254140715403284236463919948430951177258203165681812764634973715578489303811076529055997001867930144002057778405791716857895603334599189385783721063973329451816269425260073389332215004208147791211559758720938432967063110324186616135607725862309816646397156795524837545763639750384376692618908452186303454619206114183638702423226224418044408103757120658617966550142880321132140665559365771305527836456340480562243715711027488926497940265582492596328831524905955372057308491814496635524440838751872872748218688050070833619649294393191642097274552009949219022959897734327108315512229996059120985641838517896140640222347685144358937104945467459585365792779037883223027978985295009013421519601511630675355066883892863324831323213995580027851115543238477296241116820406795060104877304117250291939539445013730721104022608262827435001355381944224746875489758124800370725840278309839524819233465511365332079254847615539163746031675928347304991723276039072720769872056988981665346397415854858769306388991759542624296421325022430552865301560770221264603542887949256079685327774043429063381967747774321581694638238509289480148510560428162338107084186783849551840398446978033372387172517257793223081060062075110658576842506572)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [232516303856975216162116676039348571871158162751630018967090746390205498141189,3464762922363118755721523277585188882321702046865822083906398087031318,422945697007496941554919164178573327675216454073167088442625764064,232516855888830006492618734130952104543146183270386532223294487845430963219169,273244834624853291473939170,20122368977741343747541170777926371,127827493470416356914889502762700308665539745248692898143445754763906022623871428482345704,2297896008576269410524477958890,51628377713585842445412498449077689135082197319614862124657387,25151356591633120091309050243623662,51628623005672621085128504606419376517348705323893424479546095,51628377713585842445412497118876088134109967426210926697392880,10304702158945668765400359257484018,51628377713585842445412497118876088120802928811156239828134645,3464725075757809951448717453862773721878890472386713114664266435406585,422944692671219279685996950452265614715999434473373935951636867836,28383135668628398181085115337809122840254558882655475872459173728502426370,20446580490833971136570384234523407,3464754695844938206439884922321147186787186713902681144730636862630684,233349987411633346844764990,1904776275956842527756989343547724144042532965409174627974086898807684270260497221,3464748113424974350679457543415975578361476446781025739035885293218755,51628377713586208043840178177867819209749225871285951384529861,3464762922765122986001463153695873332973375951580840935845897524161481,70525973904127718896153119649005845157371448339404,8578235629232223008984955253366609465634791213955356933861024451185865171533435777799300871826423,577748778222614273197286405682256421368303214914382847]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2318755348609053540220186743478345597458469740219444832206201372892966225796862596339337087902795059066097416996573239937248954192101981602443298128384485455300410794412565563755248999897581777424186160883118607982448629280655679715347993182697184319589918538105891365264157369790248793165150325035805474793267866004841726667722318634361349089828532632227975267733873090769797473726583312498376881492922391286462514127615307268069625668240385389079623455053559693876846614912868753724371902184113425021784072080301325186012564840934097707270042506947273382334232019173121230146455343988352940619804835450003878609751011796198232689870887265748639494666622247255265822379860083591142759065067327028063402876724846341724792561277957766652527267640996298433437849829578168348745138769959279632642208051276413632706494449107926781204918790678584686892834819513611622327111263238267983850451478831109425484160482669713138998834091478835193507843127463315744729846755927091701899203834038147640227581249432655893643895928878317793535940365243608521919844412818012768282816874299935529757974111449342891077154803184756062966927230147203969299250131563587918504731286607496551293015526228508115914262232281532774296432437486650922483876458354668035014546074728035237589163130904443665003891472359508086476372534144294960695527124853361948256968319203028328946667444897576746465077983875142106006859001657330122653917839776580616873537833806209489571875546466657497321003643112338292996530289257719795379124113856643684262822660277814375764572602339166991028590569895922485476824643183953311612521000045182710431815810611336211186693504596207139819384697022816611986470870508407695740640156149442006969533600144420215007318006942735666444264950419339848139096047809245356406116371011469833444982291491625899534514094680207835890091449947555000307754541928509403997210578458474710070789033161736313471969118094265340923489174466707991841431513743553987082484721867452125589743479351044981681239093499274655326673829538313619303427539056113735774378045750128055474966623943228853953759304691363679177765623335733285022895174216487154906109936505717829515997951909738545603155267299987787442322662362131975515840460656572438715169237516253576982505342709116419349189527650313352733084436525453905508907539335561256719001124919841548068369263301591616911420723652572987566996316248105306838845798231312325305355542035764804986116412190404103451523035054845810402365314354240440738986061884816828998712600885265925502309517850628343570685870768305594597086978892043953666763894774898315019009796136196190838759303467468728465233890592810695069180513551134851503026029097677587326490364599495162662348670025498579674678453881224579042435961024592969033997698162690753041048163234426337375941358969932892620829968822900237999652054865393172590440347944586935090418964000)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [304684285785520988621417656,232516635086876677765762553900463100537662858107554894335566948609074018921661,304685908990675565065710957,769331548879497399524939187921207937335378457736392060,422942081396897359192397622444924633177586917614216876717071674750,422939670229695221312819203628398041322318065785191217471134379393,6302292201365459282887267714706554939333218252094767902083,51628500406019120276691570055364346410553569685426784357854597,422944692671279144985537498580482390255562276821387906872778173831,461828407236815551720828297,6302373027886902457975832163435052331376679250196170026383,6302292201365637716072775433907418855366540359970772495760,6302367041576195950597479201141977525481430739496473996689,28383351376178125124868010291086088386486718582493234655366418065274449298,310731128745075742011338131,422940675326186463749743988631126856910425262864648179185622461847,51628377713585842445412497118875701823064676101829175425641880,1904750941246655859089516053859232999777232834623052155104594997869158188251884953,51628377713585842445412497118875840532796547636772140274167194,51628377713585842445412497118875701852078895772573677474524571,51628377713585842445412497118875701813392974234861977826209180,51628377713585842445412497118875840532801565907778120809983389,51628377713585842445412497118875701810974237151917179270573471,51628377713585842445412497118875701864167858658676405311155616,51628377713585842445412497118875701864167858658676405311417761,51628377713585842445412497118875701864174057611390491922017698,38874100146902976914085539631037258379484461196977945521370487064608943523,510158041147287458910485859089897532385180913713454902462787661220,628634369274414293945643640234026768743937902237178667988440853926,3464721778521663252994614693051030615201467774716348584082003974466983,3464721778521663252994614693051030616175181945210574109909447732932009,28383000809649465368531883565474048249566505238610606776618352611462786474,232513542632648420299013190168363403260448809941211756799714536579016925425067,38874100146902976914085539631037258379484461196980363373009716322958355884,1904750941246655859089516053859232999509613003204050404988779788793244063537704365,280462349122434810256829511201481500825937310373198217918131296685085260819888,232513542632648420299013190168363358680738480476984701086794309680852335078833,15603719710692604797661315513214836734174868357439190985787733221142282821032370286003,51628696580425455763297601851977296598185977083396395541736885,33352703069470525884137734941215638007554120315269158252851189695518387638,3464754695844938206440250297730479912516737641159031088420848953208252,127826582799908963837258090222280128832971647241787457862766856694478062472842257365413315,232516635086871739645642959562200210791268994384416190276974650848612508249545,232513542632648420700796774022071751087237224826192419598191910964366557851083,6302292201365459282887267714785787937698335000794687090124,67236926099763944901485912468204850717068896054734,422944692793911712963694397830092013036099029010073095811567463887,232513542632648420299013190168363269412410841967626506144330742044103371697617,1904755467798717937250750927083161498024711438020172908770981263927893682306166230,37192671561572675005911,249913362983666025192138593882886286809,24831856469675042155978825838910890217351967280826114636651172371386675591386361277919,232513542632648420299013190168363403282232200608111493212623600985639175630309,769322778486994541368074731641019592495670901509205482,769322778486994541368074672205388826074611080137813494,28383000809649465368531885392886470709583688524606528454889230563631705594,1128486805102740583476833000802514787100487358442319359]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 14915767097765794250917035547325702556876617178581343271096256997106565200576468434806238867899618603270172167267256472879700298059840146335729415941329044997594055959215478045953709181038508965904697389449969900322177960823432136123402295805988304308168355150075078008723266075759166229983284820725658383361268957463792199652195030873717024747721811589557969585349605677616163088635523820187330216378949472693855470873537118401251637651925535384277159670125032028573475063721995527575266097286393241323599338437778365936314290744143983124226768741572398750524596052596585458690893494834628092341368308259129539558724960778601959695990816348518796320140229684310326791788396708619264101719874534326437904856252483228087870650725090069794150960424327176829130817102584829850303310647581094222440478592160310138250435593656840293336072003614801114210297633583881942031912049984711092084117003177878760384394739431218755017487454373750500160101737276775943988506917715588382747433946041292831742283932172654839917189984386691355587494848574004799387743304632845161921678786026784737161956469926168239866661929273694531300934743515326792016005370474520015625399992100678751596106679002710067228579579520302815297445067918122067289838611654724757201884838632940536922376647557181739102187583233825830318390075636120032446527601647132904199320084543274484957648620897024631677347571720655018674038630600454970132221716402434796364071156399575124089267938626971965253017325471322381186938203896011750662817633037274785389642167435282814996573888169952796755406042513755610069027018728011076134656729027915305495766023543059911970701767025783873734354697728742664867036082527609094451878070123315681752592883148724301463909716512268663309920690008990210542796089338006651073824407402689530534799705419811445273912445326466417626974813781254057900231062940460581772921731648861278425873980474676769762807132670303726739919751143952405273720952486207671117454774841416804089522093091879472551061464219862927100043346318218433748027273109428873116572771523074884783135449551322527415508006638507660841238876987291090276705526817313023234507214602427639042690901481078465481791053537322426651754117281056488391490304359198686549868193162078751990579952258846754720286039449389703795758648703920798365684110851216454976882679561661883482587070005305680200199405293470032926277515036534437427748537444394928337964807571557178603917492446012167139319437348748265626178215446371995560518198513437339269890962061700773472144587496652932760239295967073012254126895101967891919156405084081510970926025565189082250440998104684583799500455849802400473874841280748318319387717399156004200367849951336118604309275143394707396202286144219598210003735683035908378078569830772999235228065603726834246924655482361310659410732727515857544824415432822273477044348824320020496558292909860734815447721989887453793007806155796461526484668550238955428431287670048823002235691746693506144599390303384100469190382382702740033857502092404485262356101250413505181204721781067155431304529471380367792982373338963151257555487626649068641564705875319833680771694960895861589209165789)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93911471983275700850595052759446301590239808073672]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 457 s15 11776 (Replay.Compact.unpack 457 11776 38236127910294608449418162780117572508842970309289543321691507627748864187296750381519333815571689413453720081452317707638206559410892961212658233505242387812525953824690890896971424246904736051513492177845287670680526524331867163121866913995880309528183420000629879383759014007517067289678858342690983462352217849083656182245043695200328813019041469054678523531682173092978607764514326568470325598620797548092645479915841585655122291236893625228108022243436754187881759876056013247860705335230875898739989286942000580804017149012106804862845013783939647541317909136736691487286381666624901825672416483175194519048242828951896399845494552760099451232086750040321179896072389409375005167354725472200706658221070397302962482480963455163232888679189125100943384326090794307939719903647474835086227024183104312531015926295380048153301046108790773258709788375875268442690129246954776577077613488769524112489729465682105889011976879307057807312358200455093056921364557240621187842246681329566341471012540533380421634168039842814797487078213120689446436578854694095342289731289188929885518986285745469564714199900274985335499456647270433595262939709169813446803846441205799353468902812273577671545180410457417131200552566923291163114541139095771371322415680032692577518220735109864964730680657889499723115579382065678891182107025309225315793354483960137108502335531164475853818999739497983444170650823840328800611856816298177193736239949099927341801585685291280006483042622700436658290713888389586099160498591365777738698325257656227605205466873198107452902507612426046376802998990605060530453634950077275019269981123388928355584094200128049625660292151353760222749313627914347249798987709506928181738786223218749474220861680596907906992125281779696614083056753031926239396766993100905976236199582637594856853486703481348119212094973331905558881016713215056822487640736856178751268846756096052311277439721238627034921914485012106633045782578420955647077586179767318178740050842201702081440095914198675179133527087761298745078076440872827765932268506222815450136898227404225942698295725714408378674141997450762449259163140275981579052543333449633916055278070391712619631691364540652582145096692788680185251125294296031106439457550871269492990458760455696886931631732744367981363160892879195862897459215170119924913718766757541843299499014363634099745485936868478690451635717177874265940199273025216590278489374874181775941402943394735680820850164571221418353756856)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337527050635938222881557481506375600408479563451217286422069248 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12232
  rw [show get s16 12232 = 231584178501592337527050635938222881557481506375600408479563451217286422069248 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have bit11 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337527050635938222881557481506375600408479563451217286422069248 : Nat).testBit i → i=40 ∨ i=44 ∨ i=53 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337527050635938222881557481506375600408479563451217286422069248 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337527050635938222881557481506375600408479563451217286422069248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337527050635938222881557481506375600408479563451217286422069248 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=53 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
