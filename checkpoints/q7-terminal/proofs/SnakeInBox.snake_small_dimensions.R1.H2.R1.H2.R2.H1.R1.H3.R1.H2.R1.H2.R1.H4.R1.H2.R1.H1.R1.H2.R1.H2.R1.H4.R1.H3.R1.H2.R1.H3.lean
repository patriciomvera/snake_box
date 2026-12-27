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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348900355) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552966797)))) (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 44531361882121) (leaf 26940249612301)) (.fork (leaf 44532435656717) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 45631141994499))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 29138736029701)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 117108257235091) (.fork (leaf 117108525670547) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108525670533)) (.fork (leaf 1237015) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 118208171532435) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 48929945346069))))) (.fork (.fork (.fork (leaf 31337759301641) (leaf 48932092846103)) (.fork (leaf 31338296188949) (.fork (leaf 48930482233365) (leaf 31337759285257)))) (.fork (.fork (leaf 48932092846101) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307817394313) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437539397651))))) (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (.fork (leaf 85231410240267290920763402) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 87421711769747) (leaf 120407194837147)))))) (.fork (.fork (.fork (.fork (leaf 120407060603027) (leaf 120407194820755)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736230924)) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 103914386137229) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52231030448159) (.fork (leaf 52228882915351) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122606218043535) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 53328528793629) (leaf 18144022437905)))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528777241) (leaf 53328528744465))) (.fork (.fork (leaf 87045020344130017658339344) (leaf 87046201075363972919820312)) (.fork (leaf 87046201075363972919820304) (.fork (leaf 87046201075363972785569808) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 21442960056323)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 54428711542787) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 125905424130211)) (.fork (leaf 125905692565667) (.fork (leaf 125905692598437) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 30239724199971) (leaf 56628540203047))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)) (.fork (leaf 127004935774371) (.fork (leaf 127005338443943) (leaf 8486322024707295297670))))) (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128105521160357)))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58826892337187) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 129204361732267) (leaf 129204361715875)))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 26941055131685)))))) (.fork (.fork (.fork (.fork (leaf 26941055131661) (leaf 24741897609229)) (.fork (leaf 59926403964965) (leaf 59926403964941))) (.fork (.fork (leaf 33538393350181) (leaf 26941055082509)) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 6936768500368374268044)))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (leaf 131403384971407))) (.fork (.fork (leaf 105015105872015) (leaf 131404458745999)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 62125695688749) (leaf 62125695688721)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057))) (.fork (.fork (leaf 106114751766697) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 63225878470707) (leaf 63225610002467)))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 29140480991253) (leaf 31339638464533)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64325255864341) (leaf 33538661720085)) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 31339772813337) (leaf 66524279136309)))))) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 66524279119897)) (.fork (leaf 94300641436780481776779288) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 34638576050203) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 1548349) (.fork (leaf 33539064504365) (leaf 33539064504349)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472861) (leaf 1564735))))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799)))))) (.fork (.fork (.fork (.fork (leaf 69823216607263) (leaf 96114251527134608588390430)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 140200551768223)) (.fork (leaf 9371806279240076607646) (.fork (leaf 1581121) (leaf 96718788228420168508112928))))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744825)) (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 106115557171377)))) (.fork (.fork (leaf 141300197728441) (leaf 106115557105825)) (.fork (leaf 141300197728433) (.fork (leaf 141300197728417) (leaf 141300197695665)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141300197695649) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 125908377182341)))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 6912811079)))))) (.fork (.fork (.fork (.fork (leaf 4899528711) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 48933703852103)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 5302231115) (.fork (leaf 6107537483) (leaf 6107553867)))))) (.fork (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132727140427)))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047)))))) (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912724066449)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 1728595)))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 1744981) (leaf 46734814781461)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237829)) (.fork (leaf 9003002018649834406084) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 1761367)) (.fork (leaf 65426915254343) (leaf 48934106488855))) (.fork (.fork (leaf 52232641372183) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 122610110881991) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133)))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398278219)))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909905995)) (.fork (leaf 52232909840411) (leaf 50033349713947))) (.fork (.fork (leaf 67626072629275) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918370892693662) (.fork (leaf 53332690051161) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100056611)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 1876069) (.fork (leaf 57731139264581) (leaf 59930430971941))))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132933) (leaf 130307766132901)) (.fork (leaf 128108474179749) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 57731273482311) (.fork (leaf 61029942616135) (leaf 57731273252903))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 56631493189671)) (.fork (leaf 65428391780423) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 59930564976683) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 139104127639781) (leaf 139104127639725))) (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 132507192058031) (.fork (leaf 140203773485287) (leaf 140203773485231)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129454063665))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 141303419363565) (leaf 141303419347177)) (.fork (leaf 141303419314385) (.fork (leaf 8892402629997261095088) (leaf 114)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863)))))) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 113039213253971785714155574)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 66528440295481))))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956299993)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768189) (.fork (leaf 141304224653533) (leaf 141304224653501))))) (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358953183)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 141304359002305)))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178761) (leaf 3326217)) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3326223))))) (.fork (.fork (.fork (leaf 3375377) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490067))) (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3277077) (.fork (leaf 3211543) (leaf 3375385)))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3162395) (leaf 3195163))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (.fork (leaf 3490077) (leaf 3178785))))) (.fork (.fork (.fork (leaf 3211553) (leaf 3277089)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3260711)))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3195179) (.fork (leaf 3375405) (leaf 3391789)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3457327))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3473719)))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (.fork (leaf 3309881) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3211583)) (.fork (leaf 3244351) (.fork (leaf 3350935) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3342661)))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424585) (leaf 3457353)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3490125) (leaf 3342673))))) (.fork (.fork (.fork (leaf 3162451) (leaf 3227987)) (.fork (leaf 3277139) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3359063) (leaf 3211609)))))) (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3490139)) (.fork (leaf 3178845) (leaf 3211615))) (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457))))) (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (leaf 3162467) (leaf 3228003)) (.fork (leaf 3342691) (.fork (leaf 3391845) (leaf 3424613)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457381) (leaf 3457383)) (.fork (leaf 3457387) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3359091)))) (.fork (.fork (leaf 3424627) (leaf 3162487)) (.fork (leaf 3252619) (.fork (leaf 3277175) (leaf 3375481)))))) (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 9663807495))))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12214255623) (leaf 12214919222)))))) (.fork (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 647175) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975))))) (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10604339230))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12482723851))))) (.fork (.fork (.fork (leaf 12483387450) (leaf 647179)) (.fork (leaf 1695755) (.fork (leaf 1695883) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 13892714512) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 95667712540696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))) (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 100067235512366))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606)))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 136351925076026))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16643981391) (leaf 16644694136)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 16] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 23] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 15] (by decide)),⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 3, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 27] (by decide)),⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [9, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [15, 30, 46] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [17, 29, 53] (by decide)),⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 25 0 [27, 9, 57] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [17, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 0 [30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 13] (by decide)),⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 38] (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 0 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 48, 34] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 58, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 31] (by decide)),⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 0 (by decide)),(m.bitC 12 1 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 15 1 (by decide)),(m.bitC 15 3 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 1 (by decide))⟩,⟨(m.bitC 30 2 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 35 2 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 4 (by decide)),(m.bitC 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 40 0 (by decide)),(m.bitC 40 2 (by decide))⟩,⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 0 (by decide)),(m.bitC 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 4 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 48 0 (by decide)),(m.bitC 48 2 (by decide))⟩,⟨(m.bitC 48 5 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 58 0 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 58 3 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,9395605508,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46182978195472,81367350284305,81369497767954,151738241945619,327691245096980,362875617185813,433244361363478,327692318838807,362876690927640,362878838411289,433251877556250,50583172648989,59379265671198,182524567982111,59379802542112,332092513292321,340888606314530,464033908625443,340889143185444,464034445496357,464035519238182,85771840229415,94567933251624,94568470122537,217714846175274,367281180872747,376077273894956,376077810765869,499224186818606,27651248175,19596021808,27651706929,23354118194,27649085491,55572729909,57720213558,62015180855,57720410168,62015377465,62015639610,57718050875,62013018172,178140481753150,195732667797567,230917039886400,195734815412289,178140479787074,230921334984771,230917037920324,459649822396485,442056560644167,477244156055624,512428528144457,459649820430410,512430675628107,477242006474828,512426378563661,21208928334,24430153807,24430219344,28725579857,398961164933269543421546579,58794086484,63089053781,55033827414,58794152023,63089119320,63089512537,63086891098,34536232497912903700572,178141555495005,204530908565598,178141553659999,204529834561632,169343313154145,239718501879906,204529832726627,239714204815460,459650896138341,486040249208934,521224621297767,459650894303336,486039175204969,521223547293802,521227842523243,486039173369964,521223545458797,21745864815,25503961201,29798928499,21206896757,56109797495,59867893881,64162861179,55570829437,408630210234900743977504894,261707661021311,195736424386688,208930563920001,261707122053250,490440443531395,477245765030020,490439904563333,208932176760966,204533593116807,204533591281800,208931639627913,208931637792906,200133397287051,270504288948364,490441517404301,486042931925134,490440978436239,427975384820241810414702736,230925093933201,244119770468498,230925091967123,244119233466516,226525971714197,261713567125654,244119231500439,525629111111832,512434432610457,525628572143770,239722258862235,525630184984732,521231599505565,525629646016670,516831405510815,31947657376,33021399201,31410196642,31409672355,31408623780,33021464741,31947067558,31946543271,31945494696,33020809385,33020285098,33019236523,26577834156,26576785581,22281818286,3664450022650534889795930886319,66311590064,67385331889,65774129330,65773605043,65772556468,66311000245,66310475958,66309427383,67384742072,67384217785,60941766842,60940718267,274910391472316,266113224183997,266113223659710,266113222611135,274909317206208,274909316681921,274909315633346,257312835670211,257312834621636,257308539654341,556419732115654,547622564827335,547622564303048,556418657849545,556418657325258,538822176313547,279308438048972,266113761120461,266113760596174,266113759547599,279307900653776,279307900129489,279307899080914,261711418069203,261707123101908,547623101763797,547623101239510,560817241297111,560817240772824,279309511921881,274910928015578,274910927491291,274910926442716,279308974526685,279308974002398,279308972953823,270508584964320,270504289997025,556420268658915,556420268134628,560818315170021,560818314645734,379611858025047785011482856,3723878398533908715133967536362,33945864616760112255213,33946116849130403926256,374793864665728548109258996,295012731564574974149791990,27451673835331179581689,394127675786517427570020604,3367337155829698736959615799549,251482546378130106297258239,311907879299243541086212353,23909610725211147211010,2416152836,4026765574,6174249223,10469216520,36780085514,38390698252,40538181902,44833149200,3490025746,4026896660,7248122134,11543089432,37853958426,38390829340,41612054814,45907022112,120960507810081,129756600832290,116561923903779,116561923379492,129757137703205,120959970414886,120959969890599,129756063437096,129756062912809,391704363136410020340699434,391706724319651455163306283,391706724463775439332184364,31289353326164871090477,33650536567599693697326,394124871286943072905269551,33945864629959086248240,191337842970929,200133935993138,186939257491763,472847183614260,481643276636469,468448598135094,472846644646199,481642737668408,226526510551353,235322603573562,222127925072187,235322064605500,508035851194685,516831944216894,503637265715519,508035312226624,516831405248833,111413072194,101210296643,110874169668,37635807919851809476934,379620269776376397173166408,305892768649057683332469066,2079954478262363281442927645003,115708236108,111947714895,110337102160,111947911505,102821106002,110876397907,1399406601705811616492400286812954677154139,3060334074553449714211733901660,20203726429766389912307142815322466,114094936419,29856974723800339790458176694391140,28558900489821163078034899138744677,3783414369405650210799482769766,461828554846805744978694504,473913975381508598435877225,494455678061052546466845035,24339961177120204072243441976840557,3644784427818549221701916823918,2416735834053376898483818205551,3723878398829110705291095970160,22068380863841420033864592079065466,158197117715687752731464747466059223421,2367220645020199975997378335102,295012731600610359648588160,2060145022143449308805405741441,2139382855178826834701491671426,113021456771,82956423556,2981099858849717077200128315781,1911609144309427916660282003847,102822875528,1911609144309409902263651832203,1911606725867492890238977347987,1911606725867474862646328332693,6302379014198768745669284598125295596097310737496339288545,1377619889186065078919943032865463420129767,305893211515041635553841641,422945496802432151663706191554301875760753391399380730607176159743]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3478616948693329796302452275764038246223372630616871140435345937290453940093183304436702489564494566686445580334302102538584704592864925053173535495815962465250817610527788088974383533985631663496505365387136288636334207648665365038646164430020712145690691420280405596861822266383125753169832046751561053697021503933974474643467835627931644413430283986358323058274245889378982798243747340142172367531393613459138634417854672588674743361470102557138207399327197033598645078912009093829586456807295211240958018076170994525450742634826237116765346210562222571347577485518972704233333754992315811639877519914579611787772121623243920315862230797547622573876865675440428636744571283606614499276773247337825036703151227161140668064689516483117383887986584229690961121462879841136000163031160786407627237221498045742239834902959399453239093219703543721866231753726395320643168614701289283826118209685673797933986010687134753891938971306865490293974360981595843271989552083228135351707019920501071102031155537115024904205790918978029129186610189121878275943308374293203282478114719800085273491239342458994916642595603848197876620570134965481100900052873052729970367784142153650200023797897658996691980314062485204754708452725680944311329371060809900378397538360054463076029215767781344828832374248555896486409874284846144156431370871988581885765221720869001611915450650552283100582462058771164317559625787261676790463445668772863275339633583395470303125983807098677732713518611505657149922357377026797245240795588754809645618508154713988512997759380106827126541182417649648064551718180722323620558852538901175869572260534833788519180098545319511848528055007984441383516635518323341003301323369056249479696298549633498321279141707192796484364262459568342899044490056254253474474376005427861050415136160865452054047382732870911112669396005281625938817152237446694613165274527212090852399059493147991384360716013510500058306526847404731917262299291813609774728365695960573925275809218571649536840584977245824932331090065361714712749700427237883657619185443933168727973239396049707484683183371312078737661841401766946966029131625177245523657141111780206944829198902433836199369447020806707184962908146967720588257946767732677696314393712361741795521306034618503580746444213986401022039897395029023770855022564330772192178950033316219172884525083618233844173638814001302163970542868200166320658422146154643081488022215462157629919564312532697733340147612104794213666886052546627912223754454434280268042727056891849449203237808609749900393928029391107999195445681720594710045898807935311919277377982876199635671365273255998475966529835153693806324517393539275792066002631150704602744590801124372512714797535668208006801359191497020239216234604506877508966121304846790195742448566101832388676126648176450186127276918871136904484082533066763351901937794866429595486536730646705805107881604947927109928093084797658877260414392595553499329692185562257179872816373259157132010024182141677075903792481205413555895530587568539651700648701450288105993164996885195459536595313233331085043175781419999407559710041827355359629075384400321425643894103229033578061765117886707761180899104655159899257623119754320303972450386064836014423234640363256133446287609866308484056670827769948919862781778970678207683511064932294885880157281723125023193015368810815722927285583857439418936261857578391846924554659783617802026550890675416415221229802506974919617952402887176257397712755732187548704481263767329612559668592307717461750183663856006272736837498405882718448608154881217851473469258635897123580994928274920330866809841417100998441216656671186335413290299108046553698707876574613016908318307506848938679727870307736674035094302450849153155092132706861631948553119817486657553750331757033870477358536668492206863218080374671075155396294349238702119905627242757408481349401420072378473794738910751383395597699385970512480539308216940204903982932298329414619430160558406524478016953161477740078068676545902346047628783171493817809732679922561433792777921825837306477791241887450715027334291424018526907234931848318166443675591671618574661713922)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [116243075598,24989077512599129068293972283920911,2060145021258005580073207730704,2060165574030118826483497964049,251485055297462513474867730,696978715322273208257674721511243397075477,5709682305685905030576451060872606052309701142,51629088899283917207837890268448551915136792498901345470157342,291385511383846930658562592,36750364204313750999586,461828554846805749273661988,295010370147117758516138534,85080409585223917500413821525277938215,278084965896596592349352489,2139382853850643246995357667882,2387025268239992790898769662508,3268312835528038054057002471982,3050355591687630447788254073393,2198811229291259196762999067187,102823137845,111410909750,84567364151,110339461688,116242747961,2416750342639168027681126224442,102286266939,113023685180,102284235325,110874038846,101210362431,696981374102803172644007211920283954680389,229719520423821944277668422,301057360662582140735722056,1709784646780773366659653855012440492937802,30551231273664879989325,113021522510,2792885824475721939356834140751,83086161844304760700203810415336297042,478750269027835068952154707,1306833179470066410762686191342781070578261,484784271504135513069195927,38875030319375692167724100704901160254061825338569940208960546264439788201,37929982871568310833837,3723878398533872666537954611886,23446762641284667271572897463931585,21012873488846466820699227309609672,1176138162766888997800771006289238808531660,102285480654,696981374102783342633197795423551758406352,3819501137640592082,8578235643157455768489013603244159592969388336451634329400995490943361862702647365012708045263871]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 152112925091304679271778066908312129797922769832902715622564352559564802948567999622202897330574126174049195375311749909897385429022698971814819978671951166585114778689884081124063021724827888253931194690207484448387926749741284117063018821393785257662714883219272952924327994772061768423015496432659973054854281543993003354409305716901799860044710285851404754315427287204062973135141472161703422942124252474780581393828891255774044704931061920509473042563561665194983837898530595656714759587282162565000711246899873231546743554467239042873271817951490884029561646388887983193470058122299975817970163396155898212058344894129228933578467185318900245968643727440926982901281500211171178017621677303038084231512166268539853637929551473845896514583106829952822170272734807647872573852223653334877645092846527618733687388729039904965036775428268871632660434644249644882777674255307258939593995784101972116655019216084863272796489486336894409341864913445322371649540633164586462739582499923604424609841415268908754984947155986267434496372809494527955698499467687767201519005854434774014121270839419783955963968305283124203600869272121825489938785063901357226458065289613068059695583859068657786277130674685670257373578983041425601992884101922181170345292778993362071477322504044954461927258921932234670706832735187283629701687850701122897766115432073732698012609782766149946207344672538834092463306379649600068026529370994044624570656743519668453765899534551692346847188486087770154504336172402557533909177982641151787812428459288166629997471719813639123986392511610242529884696116439216394906016902241634289633348610655773380293300288396108370936310755973859772038859413540581888602709513582912626986042828537139926564576635550126357116234113715818652648650629960572901203512129527088204916759352862604161614015313731191034648902646520971601434153121712212322422418996819873174806049399840491724521666175547921646737021916677368855355439644226463481005614592886713018881850756374933053097766739618414239667004564015091096466317409210656159454558709362007006616268945970631425416131141726767368622427994916241121860379106803870764559581389204532975033730694393432746153429542737205217453592465353119842725091964610585715352016486474345454023087664009971060585131520778427125994079587155374851898190094164289410983868552743874000934971856517344844762691676525091435091831658918020613388140354717129106405114197686002489419876714107585743516592372053703054797155493855689715028445620631546551071076932577758795382600094320919334406892434998565346098525348783557970283215195718260043396299216962609887885871938427636823921332089544678033243484782766714171627759531463866539048598841052882387198646182373503077410657455791998361002702726654450525002361960939315410218750195190516791347438573516039186278863444635262127096027483251280487987656846812946291842171684060905027637784819036615541406887144862553363225428413067653357899112)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3070237586602510439716137669641,21013150787415266745880804713436177,233350578013686282263008274,101211739171,422939670229692228156975240950823261794855125398027496792265233444,2198811231504886504404969624614,113022506023,3080142315842685162934636975144,3080149578105511013968670102569,3783299521305122794240196154410,3783298312084155274431668622383,680645826567454980598539776853850388829233,2466236504464184582819367490611,470287788290532664729211970,105505985603,1938474340153056681989179226570437772317765,8600633083084023788327799076557895,470277161668759962972722248,67797605706495997883648211980384343121,680625883360314897316262491129409117262963,1904750941246642379113972644393549253644685116143593614722009365775428024560686413,299846663739403247293076823,232513542632640190164388169150185986148519239812067059622699082873724100580759,3070244840157428127491185907096,855683116927736274629962656939991775831081579328268655428778215883263523858758502978528147215543445886361,769333011496171948476566213483542156543558236165510566,1904750941246642379113972644357625178023682189688417490612634950081530288671200685,15603719710692494369701663902847456527195968972149894324858704803141921010396772603385,638526480086685504301720897597417539484515614404294047240403686911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 515425132245396357557410845019858071665720600822353289478467440492739134063423715615806221938905853623442702723468152590837360547524083594932706226858500794544184275033601941753955571152852068243270699971841631649364170477940274179325362151752310592037480351207822329874768876264946633726161115559448074580528623395302921905558854356175412022128983424576134676171335712768914180030837504685833766063676144444882323099453020992885092145843419642555929798622203238697995557304683075760160652053090695058490689015947389675004945359514848069016323898295321911936682630534390147496130998935217263173951029693673323996670211648437839820658285695044939836392982929820076375606606558586762892179121510695395473378249019518750073463715045180203581192956037176654905164106080769357454078772996043804376210534234206628509005928010054595995177930399413413608771758921971458742242476420530665709465286777893316501517984358385940711886482739214122737812614606254193791488786534873712982379371251530851376457324556879146058622621881225953170018520570763186821574956535297542659995225773748820914560990280300097738947524000906348669669036972726965452155119393202851963014770622100895526739901710880271037877353768101143349914154471437672121904664438764411173357456043529802047871288948850334005866788416571217982861666679175854792019854972116946254054664548345484010980252703712515103124710438915451336780603280310304997436917394419524531277982209565802482072740342522042437542145308366730561821552290458649932934845201713750609097300044049818915235600539547638254509711762508692670936033846806423773487111593931503939853487203452844641016103837191203826888552233927379756292182285762232007122653695098353263448292452616687548841193447316935602216436206289122472159610211001415182310769068521018327170511498960512430382268181104537387108431651114839709899844983761767598362750264243437934214589398564644991867039748126108535116139206534766659079602445138804907229694154502849931602347851720095626460873181092713268563383054924713863259498851431671245469522338302925844559325543638156651576032362824347083059303663687753520179695295289267198935853216897195259261200370982959106630786233785370722955108398130759795602371541671194022862773149768980271556027076461028962368914686229971761161276854404548106787495624863546184561177790808350025162983417954640598666835677666104839917976352867828096504740285836800076588482073961945122458014517631617282019162191613317342547004620345724734203002559088315564527027182499958979682484136049850655903656829743022439335277657886267595631908501280375345140190898792685820371239902068111851154035201788551893274734087164069436397009660323407273702074627390122780894211330399085656777867857102094994602007851481325599218922286419990170439312381221639302398212860238022119356183078325194105659151901774239256931573539461530696)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [232513542632646774794186113813185239964299733649319277217691209244932126971436,102283777581,680645826161727554313344698854611398825519,348471078423137921349938115633373815903830,342141651411381972210357849,233350873089307347243701853,105503626921,232513542632646774794186113813185239964302392754397480430637770843944269551542,85080896402656397139494066357909395387,105505789884,3723877189608053071708579174334,173989602717315351207072447046029673193389042382694550296143603316285824069452598329560309683969516500600736251554602332243236863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8518746038279809743537689160440965875889961864271794442559722656540325569071079469047303609558374324108352093120792097766910564505534995549849165577436063550707201015978147426626714720658171121145232463386938411270258298202355895484644648646712730999038558467855325863784647585589375295960153705666575931453630540326739911487534357107338937864374513572448205901407732334275701738340658325816992891421022120867298149457282957259154693407494424859038596622981177223090955467710373010693236808102522002815721499939486610630865716535243256684567695139145031319944215745355357572255899323249767310996427188946309478710758316106187472204304719774118241681426400259772300376437124878474580511494216229091765497111823402865041492045304860883340102420545697351483495177852697491940109413736724224680609268708526596619327638429983633298617494864464862416046840705211024574629305870402244873209448996308110864855794719412967323105116032849251501308433884897471026377516788245395686579231748344076040990271711131778103166855645162328482345851105150467520753444180485556926280783299507157000303755429506526803725305927279893189885646074736997619862191453986526947397896695909106119940503467116165960015317105817625582732720994241492452601785619576806551245442273721633618220668589492138997077891821298704467858364129446109718274790059695381534609441265276820495192300767013014365064944270931136272710818721685633254678781353004335120881706272629141305038945459894109427769225255605623936175749562059047412016236596591660846607071903018935028946652278693386869376262829915116914368105348823852417995249894013051713985402916688292783965027674022845890451461607382791569736773731651582531942400333363474502433617032646163051541944561011588193811608784466071164324093714907310802546544928352606994257095601040436607184229877776602851232264128910755861465877227700322193321154470581464547116694053190505772731334890858178537953046397666348446247349916186222259161803096117790224337954536808641739989030492289106939249541436876121784821915482582006578508981148423764525800447077777486892062293646196242982169378486340365037943925694677225781418121926393582055854000233986178155415025675841596757287306345653099766545025895698935399738690898760346556969458244406682840844727696038382015881360836072687345456082747877784937671956101080706828293249057054028931729686874039519798575273019041708432426307145190527045534076565208164791285626952524923330640893719090113979684662797375252997852391970864261543960759392960253579242345833631360682456980408281192196758406322787626993315843874010335364744584079446434333005501237868886395070275338710241842475564869816319745388410950277896076694667506268422209683497791555999571000538441637062881485081312412957367812278232021581009163847205900)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [102823270441,461828407236833154376341547,3763492480381354750471275681866,111948765361,94768896178,301056475002715806500067508,4120019211105230444883934451908,3050424501049752422387882793290,102286006604,3773395998924588214412358719821,111950076238,4129922732009881355041239865679,102284040528,3773381483992414502928971340113,3783299521305122734857978091859,3723877189608053071707773868374,25475964356764217491936660864538968,25151445801896717317554086385228121,3525797111177821447951515523418,4169529558678970041954773571932,83493558621,9817300338970708342938067867998560,114095004001,102820714851,102820976997,3080149578991026791500423829862,696982703330798930958198791397331092314471,3723878399419406515654096591208,10385831768338971542009828030421354,2357267556681259363553881135467,1881880445346907620353327536492,270832000265732524266363246,2139382855178826834700954802543,1733320387077744279796490443121,297430878405763610013014386,3050428136091370625695795517811,3773381483992360453135567821172,24339961177118580650671964993722741,10304078169458791172989369094707574,51628377713585477069943266717629792699567275977493113628694903,1822452069906183584195434551672,1733320387077744297390018795897,3763492480381408740881655830906,302266581756288516842920315,3050406367162458202950262495613,3733781915305984538622387296638,3525793483219698919142050634111,25475914766626949163754738743679361,101212264834,25151356598886822673028004585445763,3070237586602492414317411735941,2060145021258005580073207798150,251485055297462513474935176,30551285336651353069962,3723878398533908730519077165452,30830530399284500837764638853994893,2069054381636761800892026084454547148151186,28558900509164714133691707377097107,25151356598886822673028006196386196,356638134624984820550343062,301058836456188620449814936,24989077542822864908519858592586137,70456386216624323759461067773664434589,372358007887384040822151588,115170384293,461828554846790351815907751,3367340786149004507199608330664,3050356800613450082208637426090,59818018515166774244110451217749121454,30992789678531565930422283925428655,3783298311641415349487571769776,30992789678531565876414272769595827,30992789678531565930457468298041780,1938453072505124126963317885601132298508726,30506011840789780536677421177149880,479948568225676996370373050,3050483746679072892039956404667,114741616916614465504853168477511819004349599357388,479958604479581744309410254,70457359891139638563532955323616926161,115168025042,4248716608564269051576838658515,137394981498228242949207683512753455737151463004641,28558900489821458225924685060151778,28382973872741067395579627240434336754410638292398686163185005529656629759]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 54576774525449266729870245325064358645178605615084359538711661112779892419397021843874928066732122536715183126833456135452431184894683419149881163903039052997907396476682560911621795260186739723970338924400079547768668037996760274723421818682267724058614679522597496700917929399197195405353322076328138405316263290013775149588759125570277841737703318047116840113828888022900097103728626216096746178723721133480713499273635101670264375769590809414171648847308183065503504152655787726412688913497593255181768748566195587322153930246925638566138789753583604049358605248028185378201653371442865012863541635573403042929600718198563013539191875325816620650307329144129936910372276402175914081503579260421829104960332547735425940560130611745942603597796073116385734871518106435516702078266280600543378777716263900347214105739457038157726616239566812198868293704649811594439429469565818517442009867843934774774587630561002867035439638788122193512152456316339465754971532570512445645070733716043509047190549050910227631964991828064590434009925535203479935325467981271871183727984552956490416825443670525239849767212225024911541736148988074979247971071766294663398638075543825887279532155699378017341596218445991697407345889300402941234334268101771634207603567058575541235250420581529216810324415702275117344912072702113361549872470297223960354801684884357634212053171696735363360958281949616106939202836978251348674483849563584944778761462299223827515243549823727085285999063278702891974050050069768121409824746092971019511300062159312827520016042277799963365282224094792225119647916180997806995430486317110388637292602792257129494352370948141546083335802806263591101688046741269323082432735623282178655405474112450312750925130279004763332902450604467661202199162894066368384342793751742259999094709712745820267582055140546363217320279940907601690402214195849364185903355346039362709334921240704341974135591507916024040250215501988680295214692576727029021681089655745963285723932535463199012019442891342196329689417464789637789664639830036965743691286901134399561361213255369564344877805907687763381067625795384393290701712855541025054250509652378705880861370917392116467130304252763490767712808870019730080049295098334108568581632666060649324073593289901426020635883543640728728238347994988918491468097670324075891945862993235054501254561238580688436560971672627125142750422166631406956103418986055911931106977936860558765144604344801947493062700811560019178564400863440614399916520171659427156500835423613511259110984395476618341575342366733552016997286508517016456554359548415651452596097669979833462446104199042649302503631112987679263483051133207365806873333687351989310214572936943547783466357093882637326647155597926980989078342924835217733943428543389002784355397560255339512936664328487791427688951521755981870379486258561026337151846007270412213884322549040490194290976986072375173046228649843146188821839998413089586838164966486137319017836872667149605022436579373039695969448098811549512134397295750295250021688067368175002143954932483098813)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [696982703006230821012279327862065770961420,30830520495764186410572067213318670,116242684433,85080734143412216007620653001469499923,3080135061992547499192057731604,3773381483992360453135567297058,25475914766627096899847914417199659,1938453072505124126963317885607733932202541,30830530399284500837764636974946863,28558900509164714169720504127625776,461828407164757958756637237,1257893376615039338133994248764,3783299521304960605267365435966,114097166911,2297850061572911867856532838976,3733780710070000138491606800961,115168156226,37635771961429442107972,2047375332365407694500056957029573159164485,233350430241601706659715654,1911609144309409902262846528071,195868859424670205243169352,3723877189608053071699988224585,1911609144309427916661356010058,261155133526676654000937549,287750321236822341767764558,3723878398533908688737902828120,116242881113,30830530399284500837764638585559667,3733780710070000138483015850677,29856974740725743914825768682167031,3109858930269051490465220041499,2505848168459973328318717631260,3070244839271966393151471262499,3763492480676610742045980367654,3080101211478870072072065391399,22068380834827200363113491885988656,3783299521305122734856098257714,28558900509164714133691705498049332,3783299521305122776637540637495,3783299521305122741453168024384,115169991523,3773381488715303467134850046821,84567300967,93911472059502939049410984021916470277214079196008,696981374102783336583550534367036677167977,5709671416650001142840271284790201343992961899,28558900509164714133691707108662124,3733773447659456241663342320493,30506011840789780536692826153065396,30506011840789780536677421714021302,85080734083956028483959120700346538936,77103986340849304360926141043612720060,3367345621852282965716307155905,93911472059502939049430806780352119214823137778626,769322779111448076692774781107538839067241992016010204,37931099942416381909995,3464744821812841102884232663041092204302857213931760459822250860125183]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 12446693549320643916050784319297773901491324820945503234461854121355617497367026465010659963777412926419590378685941604383153463233787448632403003012166543766811580515044576677704245145776363563018209784486597926785039890720156484711153048008551061098741621289747633452061769751991504381568339800910985645622191339747783066408791460318961733179137837918647240044133227508147223751715118022124827479066721756547766040554221348696784156557485789052158103892201917429677284981251429915567349085572434703343685038871179698988948693055945480383206659651592111827316316100794739976529414013964257515160082276658301848371897899344692539310399987775699989809445679585900738812258671530211995930598788749497141431398873608704229963920014669593570251390619683178506577317727480650104762415375553844461724942744293557233363133838827955361737925680958870870184526830591488858774062221796177787201663181894197931837545746504653248194190479626994797730946137006097766318227261604014087973218998454927467424001682750657411172599116398640652372599943035621684765436226432962947175832878487633968296382496681251224776968460356031059727459707158504214263500319383640569021294585637669863507033774275721856390129101821081917323317578987635832787995325695879026237464719783440845513811473681844936109068818960794251361005727623344799249876311921928802128261194416254717703520322041857162283817936044770324193448596514344006407210203088905822210560370590011767992057154169775605845277306203723767247365046867363464239393653891970430218272711092972009939604560463861934889320765001022425781165314937699566665116781365721718546008409607446218832689880707056242504828286430562306063665976672874636642527758964455823075289325492317242484932102180998750165212906553765010601307291711119662491788434765359577257222806794084307436854490220484733272286201568050787434504533833725527848156255530383537236764291000886732144841556632565476933104818252585507005404608717500806050221177170470447112190055150673637876272235098391547935299380747294521652801858839609593691005457050096116829538416649712838856790349563272767665766528920208875275189849934314060090953303979025251461316162245814001465204300825803447634178127120890898130273620935686628319019609358524814253563841777757470328917949246848106438320332704734358531533596159302784435088601701899645643883981059705962371289136734280887163815254176203195176017966588441068195928973680554406299493572339733556762124675138960152483306946410058176150613689830873312128238432136742734976357556264568327147510407069189112874689784990473441255539202971838014117695312719339855792648088868505913143990705385628096309551058114977386657305963148571472059790009334593526939186974570748225893230455547599148631126972757913920256853689128351841258310144693085838231305873997356851556891070576450095242904058346930427320007868464868488822146737182340404507448513320337697610048422233253433707613822887508260799562440842354680966827155795883658311067118892678507054487819930990802911994354953377621036082726891498595678346127444479774039493118007893839987464)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2292419178002394448254877134422637060824081,3109780340941191465814249511954,280497946928776285615528979,13827725273538252973794966821807831565746117652,111947455509,374776154674522877107837976,3723878398533818651929728490524,114094021661,113020541982,109799775263,24339961177119318538449306784013345,461828554846790343225613346,29856974723799011120428926998322212,25151356598887265412911167240444965,372366714822651027402136614,29856974740725743914863152077511719,5397335743342004957008384139956039195459460136,3070273863969513885511768939561,356648170878889568489380908,571731539559820266956078559138598772415533,3464757989264803248125348478813666277905491027855025124915164850068528,2387025268239722568324058225714,34831632655246777523252,3050424501049698372594478259255,696981373615926283982748220930853237169209,111949290554,2416744296976998214634350713915,374784861591768861665696829,454574557099129818909023296,252695751842387430690397250,680645824944624516937202231289189549874254,301057360662648111433391183,10385851611652834860714722671238230,489630011036498777707060313,3723878399124258614864468778081,3783299521305122770042350181474,454574999821002989960436837,379620269776376397172644967,37192743583977506774121,275668146031837441188994155,3783299521304906568672933289068,3654553757219443239057912437869,696981374102783361978372380764608531012719,29938104371886057809117016161918070,114096774263,23909826915584906828921,4576057476125531259,29856974733472189105270564448541820,33649779844097590303870,36601258895891119217792,26861378024972473801858,23909718829193849740420,33059484033738884521094,288967363785980987213880456,16772098722737419833344466591986353492928371849,23909772878986988362890,32321614270791040507020,523482737404368250154556559,3763492480381300700669818608784,256314707179050564649098385,4090308651047825020622488968338,307094610216265481500695701,224887063195659512342092950,307104350097061633353292952,3109852876342722328979213032602,37191554706249825000604,34240472037204135484574,3793203037191682791817545260193,270826244341085788651363490,3773395996563116707419159272611,3763492480676610709047746141348,3070293210325411401241468673190,2139403409131531717223161404583,37486702611429177892009,459410703171527897864084651,295012731564574974148910253,10385851581424081578169382155885746,33060384698677232180404,30507259758095331026126583596063925,3773396000105323967916474637494,304684728561435138729614519,374785156793719442012576953,51628990822562457322610604769412302866191649642147164074712250,51629113452142761515822965255412100791696349053441585546960060,6302367049981213082238523439886548729226627649036902374589,6302385008913332604373582326765773146912373181135990463678,6302310171625420832587507905968319570737686467138058362047,6302340103178730383810011760074685811553201529106539650240,6302292212328104383304561724813522046562951715488508845249,6302382007354300432556596139834882679837813972264621087938,6302292207212224155557592463362446316000606788084198448323,51628524925956544166604238104677328367039144123450631241768132,6302343099623131398290201567291568406934555102158433721543,391706724409732243803741384,51628990822562457322719499779449635735635697217367695215205578,30830530399284500837729461193284811,3763492480381408751883483225292,256319134469685850052173005,32174472690159508331726,34535655966782998518991,33945288098829181197520,27451890065298370403537,34535655962384952007890,31584104809011551476947,29517529023204852636884,30108185121534821670101,31584104822205691010262,340930363327552033328274647,442485446296811935570009304,360275538129070279925767385,336094069753274360757034202,319167042423477278177631451,319167042423459685991587036,324003335781555780356021469,355439244338615427194232030,423138205676134613663030495,233350725623694065024933088,406213243949297436000263393,372364058473490014717517026,454574999821002981101968611,379621450313938522672110820,374785746963422407639735525,2971186666981249111185874328806,1198400920284492276967687265511,3070244848864345375677988150504,1267801729533547841065361480937,1257819624170995367112986008810,3763491271455336935668464655595,3723878398533908715125376589036,3763492480381408787059264888045,3723878398533872686328894495982,3723878398533908730530352504047,3109856503562975099229216087280,35049271596843900279592537636478193,236630168396478300677392952305434893554,696981374102595161235098419262847787506931,454574852247050402700893429,493256788495342665231178998,493257378863210619048631543,483583611051007752809291000,493257379079431785848839417,3961560468077506571460467694842,4090296556919147956344774663420,4090301392622498481251604569342,4090301396164705704361229622528,4209078345839049337029869608194,4209121874843481996410426236164,4209138803052015969734732487942,4209143638755366494641562393864,4248709354123799555275068382474,4248740792394188442878695841036,4248757717651027156438692470030,113023032591,4169507793586349827613654261009,105503956242,105504939283,475112864947218479671549205,475123491568991181428038935,106578550040,106579533081,107652291866,484794307758040261008235804,108727868701,489619974782594029768023327,109799382304,109798792481,109798923554,109798989091,6302322144247012275083873558479663129930717853431362919716,6302322144247012275083873558479663129930573738243287063845,6302322144247012275083873558479663129930321536664154316070,6302322144247012275083873558479663130816197597766440361255,6302322144247012275083873558479663129930465651852230171944,6302322144247012275083873558479663129930501680649249135913,51629113434178348051395414889361025054314887671230229609094445,6302322144247012275083873558479663129929961127747685621039,30255578934535570726192,34682797512225863114033,4863988760683453748,769322778486989096849717159360696469238327042203098423,769322778486989096849311402228689134435385611086372154,769322778486989096849717159359485624957328747235024189,423138205676125801732087102,422944693235306359752474593218926046742698295723170341603184647489,1267804147680352996499180035395,2505892906980683546669371759940,295011403236843491831717189,295012731564541987458784582,494465713594297782285442376,51628377713585477069970497286327824856683082234337253041544524,1733320387077744306186111589710,2416750342639167902335458450771,3723878398533530386369204690260,3070237586602510439716138196309,488421084496224636411911510,51628377770457986588105438450787330771405398721479628014656856,302264220284781501363101017,2060145022143449308805405613402,2416735833167861145145346497885,2525695107773648276458404781406,2416739461273719756116578147680,4576066273292426594,34240472021809630518628,37488252071820866035046,20447046011897116604632826269277544,30831778316589461103425851427265899,28383135660396857411769473436620740230307533482660551943725209239031389548,85080734133505068915752721102109678959,37192960029468036308337,286545674791597047582170483,249913038346299138246847887147439758710,3070293205454462146271476522359,167502525477800362327216208234809531770,3464738239794979691823871255800913578722924506377252161452234105068924,460619628919076135833967997,2357271183311054189456251100543,26861594155954623847809,3070244848421623515705372253571,2416739461273719753907621895558,696978715322273227600782983254887592304008,20852813059522141571217234651487625,208703562655783283247874723706804444557,30507259808878185001849201125793168,6302292211961613784258097599252771798625814521468018924949,287752387290192760381087126,63810651965122397204138449283530169756,2179039251643550627919248629149,162184639830051325739460439622682811806,222468326869541567297985952,3464772800011169806711670471677289619128179064668114476972359170825633,3723878398533314149815147077026,2238410805652363463629657447843,2179001772729533281170834890149,268409573888093128766496166,7601842432611695933899420826577002598989982170316887236011,411048357058066173695499693,208709403989753979929430320979849420206,19797929666752836502499743209004465,1399409259918295420372155219907279434948019,3763492480381300689674970963380,277154422952952319775224271699651993015,250569863037254002317148130494045101496,85080409565402373451361176314947870151,77103986340849304360926145442464538056,1257869190129599562512445382089,167497819305010603394005205443912572363,279811905220486822755186768686405524941,253227345304788505297110627480798633422,233350873161523274177781200,277153449228916991009379161167478529490,304682365432396758633717206,3763492480381300674281539542489,29856974723800044570495395517996506,24989077562165678022353925388541403,696981374102832879579058226062518505872860,10385831797359241744817104956595678,299846662153940440689712607,277153449228916991009307096971806907875,6302331127367093830977846467401447911221463170399763602917,146231631894184049878747856996625685992,10304672454428764718536550725426665,10304672454427731070294098092793322,4209129124560900398920000544235,305890702469599640033041900,95841590765,307100218566825491315858927,3109858921414632362678089489904,3464741530803996212613145850768802589640054304339491409048705269407219,3464741530804069814303282358985652261033409042821571848101467954519542,19148892559436573398894741836930551,317309547632615659758158690172641915485339541842370044,85080734113691976573800178541722213887]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 61734860402676171368269736576735816832865148654682723599926094427804603954895592166891457171738665110220599828004388305305368103184889331213008126574272206194871369079281801564137193469693989339509627694391095941735660920306893969284425429614860578149027076077570497845951690457933359754411770317962072061736946993869455642536025789772926116073428332287478443548920708413187764567261525790856747639566706279931853326739361129774102026251099611719413165622748007266127058919042242994544161550859136967005125164839097713882260541878606911584519835748747365974818109507385350224105258027294197538256805195888348600589731410199976404627236233037711307323051508585609062669690608779122240262114495393144898153543038168993193581914503686896017022368406750322587734131993740110190167771492851709351419719334972864140269244130725410850981406978171907592130667887022642246506154797250101625435059594573873139086321588710733705353784541798450860533947947742036918251447814294653188574251906352475501707435879044109716266529127829425451416080899800041412848608081231052741020138768933686664992850715482570187042267552762912196623977508087514104237252775078351123457861458397200274953781638864965109352252230829312538320284749663876268537989397447505478838666136922165189118444994203747409090016814306629115658771736046372507840526380304259057564712185579000874576071187090237489111765650459526813294415516701142251363042582725104638972782337144187216437564768140509002944675316083317372788413767284890446806554734395106270387715061641060123268830175430949185319989761219243383836009731281428137420074383113234436880228984278666684703201046186337572391446300833441481000368499644184520806080859400829425098278217762730180276461785912902064240991188577957943790062956201825351250639174922993571959882159024147387915459971541884661097572240642778501897073246777638940320624251909336825297527578823912399468534223060687591622361605733274107571572345315746366367884615166678492601888680262543994879498328972980238608907048194281465261882023705817004724024919038013953582492125647125607106212108065550420848112493746361928372772945955601158699203544040204225515239237852100726571373871284320274559019075614207542062658533991211832101690378610224339226830939349642325919922192986340888970393504806621591394269818265298030883164112198045636313166923254846893239711722299188126059730006079607632259998440756615398376731593592240529475794014566557118798086613763688426014680255075891135239950138202008906570122944935421186688802321686310550402847836962468463641301626419026890872610517375664619459919976850058564541462074915653803738590416052539466269368899329943834483468384765043746937710667186073844979281598908134450260519969781331620735544172392297506918276079525359660303491158582104109601529993279039442046651218673632757060910170314203569614042841081952892531381882448998408557123758408679967296577157018105815770446613002597354968751705199608399303124761247485358128677893890269306363372523041057795415525694457423100185190228470011745628570826869810225007882500172418854708710540876229989590086486628905739792025562941844778593804188397425149189241593715314673960378793482223295073818703717991427230576140345883778505093162908681951326011565274152458451833701914548688831219057519400732852303223201568115046562087862477233840188811394945333895349947066840556557040882424493707137525224647175878124734863095869099976453114381482946405750398736411985986250296447924902075304476866927694966502174045873634182629088953820584578531876341847252144335569247074380107516145293946192493809776289759274382517317597191361935948777444177824976189068462135425507456007327751853379143232333452302227084391746962549166327210954817031140802661729520604814238375775362238423265436554961868860906133171058921583062013447213462855565125243097226613152625279708284615343443176432499187799295383880443859128072402839534639741425873115382372644069966211210894794828160552)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1125473186273193690495435806302118689965776031868657165,295010370147122172668812814,6302319152918803731445886799915584350637278039703717060113,275661947511497510402858514,6302292212328104268965033816745638396469816162056224022037,422942483131408424670672725107178559556507742690037405090932235800,24990424594471444394166453517327897,696982703249649489134464017534816590241306,28383162628575065356244838658589201381594028620891913095530237236199464480,295012731672674566862413345,29856974723800044570495395249561122,295010370201160965587344932,2297893588806168727225953852965,6302322144246387794323965500313971842939386988569732488745,277154422952952319775224271699652517419,32764840562511371804205,2357267556533577324573147831854,422945898438839553995181140795485265281789206398873570929599225391,158197361104602996403881832455363665464,276876482834883922386099771,2476148492572930182314990673468,696981374102832883206426034821534257520189,3109856503562993133419739553342,193451598171349688572157503,3783299521305176813237878627904,27156489905753658498627,168822178809387606603971444087015480901,51628377776446855234710365375804921106808223329613053999619654,14929656121781454110424799922888265,3733781917667420008022474759755,10142403264407387126731452154551884,295009779833293012843765327,85080734143412216745436372754323119696,5665069925587676673362733793092482113867030121,3464772800010801971858151030073373292890583523888365508463356886294122,6302292207212045733262450606172267784012444444467276455531,3783299521305176784648696471148,85080734113695610434880810926968807023,85080734133492979066594167933251493493,85080734113695610434880810926969331320,2268172147088005049414071230076,2297859734160186512993977933437,28383270470007238516125229580498709518502775324950066086731752582799597182,30992789678531565876414268742540927,2357324384901914691888170344065,123626479682905264308842688850356739715,3050424501049752422387882270340,2693894148418124077380078542472,2270449032992933821782380903406934020234897,461842574372319363671727762,2129514395926921905593511452307,2297896001934774965064701189780,2287990063768852693607158783637,29856964820279730287453196325002903,301058541308287839143501465,6302382007354300448890149752039928926079795128989495238298,3464771149885929881681484122083807062453653228969980865938457517006493,305895130084535885419650719,167500902667128020416826783050263830180,85080734143402544010713867017989529257,461828407020607583086943914,3763492480676610735434146160299,3050424501049698372593137065645,4050661917871631396599383662255,3050424501049698372587767832240,18243686561005654557808087485114705637470838453,80427868191265314913304215336900894394,85080734083981415483268999769270230716,3763488853161210035830299434686,422945496459093280824809461229584631902837083422347736124197609152,6302292201365414681389559007057420180074143883718743727809,261155133526676654541414083,222466703393909317098970821,51628990831541923382371672298855742478400492514913213618757318,3783414369257986177419018444487,3783433726238289540885537300168,28383081740504527446767546702843456071586984392477079034188354404102872780,162184639830034395465161396604795723471,696982703330798934589699265315005591985872,32617663014660034666193,374785156793719442013101779,277154422972770233947747054236986678999,2227012519653604516969650643044061765902040,696981373615926283982157871077299003072217,30506011840789780536712614946053850,30506011840789780536712617361972955,24989127097901136677734560738090716,232514868293735083725511005509111023933433950195213398803605281057777863007968,301058836456188616423284449,577178715886279451109385750502753301634787,85080896432393560500852723380489985764,3050435381382074904257051631333,3050435381382074908655903448806,229723357652873638582656748,17931393302654693511644340717625069,6302382007354300410764567194991980700205866633126296854254,3070233959825051595825124318959,305895129976429699126927088,51628377713585477069943270044270496533287090618165351499079410,4549820305535648977971816765375507155550150387,44214974365898902536844484252674918008472383725300,44214974365894249751705042562472903095274088570615,305895130138592277502959352,3050406367162404153156858978042,3050387024349290319090063023869,262368634679266714182950654,10304612959555172107361790160674559,2466271568626570575564973416192,302264220284781517201022721,244588336937372382973137612716209872642,422945697718706586699875418259400909397369033744889146281561595652,29856974740725743968868964479966982,362686601186334227162308360,6302367044865957427803613416463867630515549144957217840906,51628990804599505805976867345132885810055374846530673100365582,2248773312146818621128288048869790425095960,422944692965566190644345538448389412344736628195028372403875389212,35049241881443712377145271124762397,4413800345921789730,17363565088512509717354553282830116,3351078359224917798,3070166259093691409269766528808,374785747035484401603125033,295010370201167567222087466,36601619197035313536815,696981373615926269470767868599715203161906,3050435380791761079494198992691,550804898609266247932789832295062168526313796029456185,3723878398533872664338930376507,67797524626382444011397843746247810877,459410703171492704633397055,2139393735511203366364064128832,3070196483124643542324197760834,3060342537476944929570284117827,24989077542822274594695097619357509,10385792160306032874741118528528231,168826884992040986871947332487180197736,274495480114227357747361977199469600629,51629113404242043523401929129727661305876175043118347033419710,27585225986602111447124855753580480,51628990804600601932204865522483926610780911467108671994372037,11329769548186845591846812948047777071921045449,307094609207245857030053858,3464771149885856357814483013915641663400950790939365492383607657242605,15603942085786783382164248148212707631711050630660954287242526015272596288879203885055]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 807353411439363973928280188236886586701766073619774914533686268668671476923264320949467613128587466265915024966908335755424972799203184901792826387580153926895455649273740024766132481613065801598781884353101550841145013405895815830663323909173035530289601270888285874861858876537900261579803311406002907319876087394831850731412396377544412978908249000275095835088678427765899912287855755343772066656802436928767454955142782329886710468421971518809422403173332212377217612713435193768051033862095131414275086521594994529475506141053891596453350091365523392440152502541688749577424594866708148826638926353607714842831520163799261622043818442071824971048466896221698352078385613234648208508503350021350628083680484903760580853691846108771562048746149996233000444945527964404263412526975792567547809894333189532244722411968354200483955833586663052612730195413495569280021259056156358372832550831980607842686599624012342021234558980751339816354939804880991405813036212553442560624950454299116143829713446909372113844108018925036245227785710943308935709131108443502018999280926056976780564952930094360846481538753704090730432509315418075200576505986876888482660032815431228720516469546485464637949984534401027293959060598387319674581922995947361616963006015269022152603223241131826874085788779766189349044760664267109713066879713975694154055556407963142753368533408947490775255191425514363385654046652771826026478780669374201209187381666970933201878026293956867782292367321178958835571289492935788339846138675822368282720017744977330058332141503496323212390810442240532522210122553236852744409702405014026819426948142577844153472528497862229831889910482695321636663253479677027437394688803187547840740784074843165783229532586958617636236908440164288947446610445863812194848099530670621595977157234272458369390632930404900565750279126551112789327940837026889900871761834829603075043966970815736404949146626078623530393008341429264704736928684604427972200191206046017824792311017285737426113281606292600148706849054948373288185877455293107930214521249695339501894279897309553061147644235502894342896821604587672095603998385408130722140219037696019752082407035990879166695825736411753244755149569093297831019005107735705154649395348845405826159913232120105781197760794400425250776682808917843273163359142653747155238662454249847183781073921539684403507415127941396067404793755518698064158901477999794023137716350772396320505155557676779219915813676190196271455976211546150494134945572072130321109775231670544428566976607794554767084230042325235907919246388809182913524557820311556645659689338271737404537683904971147203117997989226683173511610665838554778098245936807360555034318938534816248537498167922253820404411642646251309475642213489303688241964014147480735335531581879505874742061804104042634991952381445325618688897364729226969875487804291598670032271611206030897670997014223999799004152538611777411883828328012458736134025334312109445145978525132376560011915223481982532751064411919064194299152837307880647173509945580390492389392461008255804501587058522718348538343987641471454227301931699132810684427796441357479528518351011224278652798891143749022392776062010904526750728769249610034784406469866128869458387145888171756563900951878399606206549675366501581384831111339249542881630039232665832724405068745083209506797191180651978312728640156930850493526805797489664485683131202179330998)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [307094018911426702230724617,30507259758094297918360070739730563,478752777568851908727480557,162184964348604985494857252019271508255,6302382007353765078540274551968698982619787999915887993205,2069166696128345225447508863867476994957686,33832128924828120125821589575049591,3644650234838800546445638771065,2297850062753611581562071130491,2268149173217337386396398395789,2268149173217337386396398690702,3109856503120181183866148921746,253908023169185270478725872963636601237,233348511491954676949623191,1911609144309572031850236912024,24339961177119318538453712347701659,3723878398533818623346989605279,3723878398533818590357076353440,251485055405562098671296932,455782891505949016371012010,85080734083975374691255843334925361579,35273525725333334073772,15416473566350498960768513977295278,1911606725867474862646596968880,247857539806734889492554162,27585225980556892053241351174398387,37192960029470452228533,3050432971794649077610860650934,6302319153284179157112166141671551805058636196117235540414,51652612997558112592319,33649113238778796220864,37340443892473248227777,769326068248444532224258242934152598151053368028996035,47815762257045511872964,422944090486426177749676327966226409911794818588276033932978725317,459410703171512495842435526,276876482798848542256013767,459410555597586292834476488,372357417537512892522471881,291385954105702490733388236,459410703171527889005486543,513811036672437910421021136,233347625940143951204360657,372367600176287969400627666,454574999820965605759787475,251485055405562098671165908,1267801730861713414372449493461,1238086335987229865071686885846,3050430545678742395942117089751,3723869935610413561351290266072,3783298311641415384663353434585,3723878398533908750318340186586,3050424504739029172934121660891,1238086335986941628096317268446,10385792154261403704605976006795743,10142403270453049909069244167627232,7789386226204146541703005213368801,33832327020622881016240913838645730,33832128924828120053757393903428067,20608176124192823071773857920721380,10385831800987052239343518724268517,10385831800987052239343518724792806,15091123008167146522075523541246439,19797929666752245540180834546459112,10142205168611741242949953351459305,85080896363065285472934564519535354346,170826325554774173964777024070156427755,85080409565416877166995646704291881452,277154422972770233947747054236986679789,70456386216586847059251190246918005230,59819560017913150879960194246011724273,249922448552422045979533735536020300274,2047375332365407684828060050250197219025395,4961077789709088819756410569849516814822457746616255908024007530783220,305890702577699229794443765,211586961295173613380837878,696981374102595161235098419262841076457980,696982703573979861394791368157268372234749,45676788257224045735250485998009850709537886183935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 462221948228593610479496126120065938239338665677646398639477830073219572274765664511832584138907985435948383928332437029319412786227008086572565776168358258293452338404039328233849797381104451479675687651487172943597331805618555481912045668366541402684366916665389297215635599888927968203892764289551119977497568026246753848576504245770578568469208476099653132605843428070472681245338446620409313188840636581112830137186494280988780775891155222482069860000935918087769448976478304477832027023624649174850690048953111713505610985074092990436765242649318530172650278853462237181371405631719626018464899161692442349990336913508300489258880988441576743930667122081806862085308880662131148266020013264149818932391283008189991420092201419771381486317791645957612638819951908304359917179480445283714176167113986232042143285852435806105844849420817713873249962167280834242853997988366702821623147801842457494547582248000704758055802684272230931483156591623643443091254431919774917976894349284435082439233170473144738133048006063410592759141721195707438999386673409694329671514170078685006872385475191386880532400444465563605029349948516923826429087942721872402151501214155625636411519071393870023220472898739616779979215700111895629008963045669075198305477549788965401577201636380506731284128475261849492614111926753576987640315079829609208678458112098513039663974720955986899494199260012051023731983096072955955568643396674066334019893096879181046111205277067683492698033338801505963219276258027802295387772411075277782577738367338903367000248769818828687274342918700585302275036778152988585694556555893680426992942313595532657117435286170909542081967316514895609707069717125390413314722267500574643543554752980032351618578211999613707905544555936400144326477159413655271265267417598947588106660689067058533963604875351832417321096589874592753862686475608279567282379752918048516804297838553262846508590474252109748033022137173703108378531180669122340734579274514021026593424679676853589115069674455185566011096003174100513013079376644322874615346821539058332922771828299260002699844654159604488798898419330491052343604438483706114359333855405947026247392790349868402019602993769748198274036029393476467376696021252954578578137357069457707487942318914776273026666194139523891928773332023524414505738437175848421872127162249199141241120398259216556962624740251188792726282447875630931428502608328649392799648841572082097088995624058963745766417371595060341324337022303038008146564328931959033763168735107576930783629023580841573338855659905693254373188147893948930916816027418488905668696896555312390873703014805475978716387872662114003355692855366946383455866074989408489319378586427100798971785300679471223768864871057815933388394149046521299962120558789329792600190513792158460450714143984862303296543347420206547211818288291888982404330644198756432886738857791078570948947353609142187968177234607432122981730214676105339451413130216248688630453329000865010200742290136623168905545253042433480868797412476993522120840763202723594435574769936524678048550996853761801479194587217649220869641951576136859707637052727834999970806499847097569594178269757580)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [76337109623497718657709129788471994581515032386769010393489926,51629088923230987401666577946457552781862103704207505057292808,28383230039960264986958232479260201908860420136552681358214333860100350476,3783299521305122785448399151629,372373504827760416759915023,232516303870446960365967342654325675713203591300197375050571463937733476917777,374791651651070986844611135,279289906552890390252823104,3464738239794930577131833397211892865299058161517642357925108379984452,24340129601038615233457584094716487,577748412356550435810774641731773496124248493688955474,3464762922363143275649811756397587231688653381892212424856801650319955,3783433712218764044866278072930,193451598099274489729491555,3070244840157428127491186434660,307104350925728376260305510,150907894869622587603185731867889738111368883315305,3109858921414632362679431144042,37340497948865331536491,253902993706008952314042989545632244333,3464769506792147518592513209784649363159555135769586096491825246675569,51629113452142761649627436446595839640910658689331754582844018,430393531643407235837731444,1267796893830737750308275659381,51628377713585477069943270044432775628037264924172990467711606,249915472354366362556273959669354406521,3733781915305984529824146793082,1851340786573205404646491160354512563905151,372367009952535204732904065,374785747035486605189784195,10385851610443466391306522017342087,461828554846755158048350857,422939670818191469399120134226349587603593285072708385003114242700,2079954478262417324638456095373,2525695107773648283055474549390,2525695110135119790055116448399,3783299521305050719057461846673,37340209683300512244371,2505855422014891020492617425556,307089591747032961061233301,696978714916476429529413804364936370365079,3783298310312817347042902778521,422945898463323551629586665748878390537084306363099836325247230681,3773388737547332177506926928602,3464748112821882185508893730221954325634620690038617541931360618717975,229721881895328943919571770,3464772800211546534950304895077551769307022505252389041712563576120178,31803828511904716340441233947304819,308308849382854663074554740,3763488852275622205095306240887,3464772800211546534949574099657395920786674379764594354906012597887869,1047159842570232337126811446397002595320595406963008948055548676887889118100929250035445801926,70273840993097412092672193393175347630020781485487749796768165491585335253850639941023426161356841949,945175229476185881358101911659253285745361663496007772387594311357793872373686803963524469601205647150160669454023489569048777791031031695287295]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5316513270877320602657846272256047093628473216731684314800427463739176142099752449253099136875469138125518055206149464557668950532658828677240634205117967435610596144702167693452153073930744188412194724291182305567899830217449876786499278309439003763933566241395385248518877109281835698883351534309785996480490326602434026725510162761908575906270276347454562506751449238295265699857800447598875065328886746902634354155794912599511982805021468520263042702388787022598327015357559069096353971516241786231410151419169779203350080037172560947997940022892232876828505825577839845235681998220147274650908092640290273971793706857817106932995510472734244009604157109441314969130701497062504057191654072256972206602580954004172805642932700927862245324272809508843663016630406169964169602092196623333247768759856124045742363186252763009507056113015457217462044784519051314480431654323731729269511028705028389642800010970737540604709210364502445424993469673619570323268399146256880002103221728488487460494298001029870180565569603931226649814224305191732637945639547774839978777075250510181539656292233040810550680223277793157097043763343302249692577198865802758471933942081848684579328971898900764000918577409326486742133816348406204744606903455358964162494368984841712746487190121286728801450036161276787676772342457908365211844812993118660227690118388651131675650820652197423766439754825989984164116392416277871071407329334953846750788209230525437628442534318671374592714686714020180003891028507850237285500098148368210321134833539925811457127427479882824220685922292544722695688727275898464076306310375619821881684120972190893800379770977805357969790440883878377995947276301272029190418456579854530696561031594647935205768545168370485781264496151748643614897670178752356833808626955122768308504881306389183365280960582096031961436126849617554148747782207370763067214277421687336390578836714626908873032480967720465886912360192877433553262151088501951912475304689402393065139429786205645670753364128989974732391761151886045135006450654995459114228010031623060310621990659136521953135886063276558570625773366272789888261145206934283273633381279020783777557422169152185417671835236629028547689999167494961033917737009289444490434911933938660317517076247465655007934642355734995223084158245818438065656093073345484893741938311332685509032925418588752078639276411044806122691256976915815825096526325331438866973004805505744733651387856554250578559060970706110619861564329327608997158095482772370072228863212981263140849753780108009976131166441518287178042714772827181756336116340064673672547057468395734863776676127203740155176832032358905938050961493217619394038478342878581854780618463754856788554835523980056105568929349509602491959792554135805490250842785562614642332645566710804923218429812654700695446921683742642934926343544361241640657066561890534788219370333390642168716227720611707709541595022303395177149905977010919912516296298876730711894639920157592709980307420756352079523120089966710264)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3464772800211546534949573965842035693861465499719456731578026979238941,30911541116865416832086569659442206,3763492480381246611295070233631,3763488851832612105955277448224,10385792183276066169276841876661283,379621450331966117467989028,2387025266911683102404143883301,24502408684908899866776931010028583,37272306354354142867972021413906551431710042629162,37488251812312496776236,307100217071619417765323821,2047307549526969251736977843374402010096686,3050483746679000834445918479407,28383337869873905730605817899183239032345626655125237494041746805058085936,307088411101351451642340401,307103760629918017554523187,116070898748993955215156278,3773394791769709966293831427132,84416120086088964778120943507185509438,473913974660849086315439167,1822452069906255648387078726721,3464762926782664366838438019573451155807336067967935546801561980544067,225993748123297664182642430146966758480,85080896313483610685433767993596617809,10385851605610567035968202602882132,28383337873164915335667755878890480327326414938127921135055554318261724400,28383337859998869714123257908409034605981375950081028069660163790320608500,769331914433481477880915144121261807160040979720217847,3486301506421700763513730376953,85080734143383198392956350007671039234,3842681952546502449131768653059,10385792160302638583755159471170822,1911609144309427916661892883721,3119741889989765757008771228956,3763488853161210035821708485943,305895130102515090966095161,4278471909355921905637562000705,3050387024349290323488914843010,233347625940139552348546435,10385792160301605530045040577783172,459410260377623521054336390,158197117715687752731464747471428068743,93911471983275036236488207064448566051518856668596,7133802972878185909,6302379024064127756104203765616444835389004142410414335415,31073909396492041102154636983477688,3367314186239072009213235209657,19797969280835569518415182232167866,3723878398533872686337485448636,372371142041228717694526909,3109815400085126236027799545286,51629088884314120420009752542886515257474295091176058427712967,3783299521305122741461758977481,17039772999334722879350224727990971728993461706,2466271568626570575566047323595,34805823222997214465552374582715853,175073382935955590533064253011583881230644441024658524158777451354319250211584733312394702,1531978879875403529787747753714545306968126064877669522167195328320469395422206838898977547727,28383337897851501604671601797254674665696172079623906742695643195043653074,98525619667,1257893375287558382342231795157,84415795567535306647334745246839350744,28042221911050895467994,3050483746679072905235707635163,3783299521305104727055732286941,276876482798848542251853278,3783433712218764044851245458911,232513542632646774794186113813186934967953422027099759063773270890525185156576,646734919404947560043972832011756378250914762469992374012905399777,640152901175662735875352955281526976230983819007458054559510963682,659898955863517208381212585472215182290776649395061012919694271971,666480974092802032549832462202444584310707592857595332373088708068,671417487764765650676297369750116636350596784381946846954611025381,651671433076911178170437739559428430290803953994343888594427717094,640152901175662735875352955281526976755924802934908829550987453927,646734919404947560043972832011756378775855746397443149004381890024,673062992322086856718452338932673986330638536320129651826483144169,653316937634232384212592708741985780270845705932526693466299835882,127825671869992913876596030689916480730047011107709753119197383658241567788784636567692779,370025925411830668109362374574403555629349019234579303319056491007764110452204,1904750941246642379113972644399539951398683480359268627881777627566193214381827565,232513542632646774794186113813187113395693082079543506669602153736206419109358,673062992322086856718452338932673986806017183550250485545246598639,370025925411830668109362374574403555629349022560934096027145713249303669188081,127825671869992913876596030691523590431764048445438088343643858986922179287918227035923954,1904750941246642379113972644381576633926690351332443965354741210487311734015206900,12283033731942030804195218721525450053614824186925688416974441678243882798508212846908289042228725,232513542632646774794186113813187113461035272707882410785154511087665970095606,651671433076911178170437739559429241656498234855852616374719620599,232513542632646774794186113813186934962512227713320212983797539467343501075960,510131925927309987941065348220255243397134388317066026489840084479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4202069952187606716862985021350799695664192082453811749157657396231884345082574813359481358491484258736300374852082528854012315855506111372297506658554305887279764812116970831766237451377251119616878771775419642580510567181441725237843761284101576086738542221448655816113778048162228151224152595459982673574310823441717570953706967133260774193536106164461075808397136807093797267353824420852963680417994518795421625808910029355464402570275003859484092905642260505320416233627166138023336726285782088757808618991823632005436538608828484776541981618719126779237832649698849037785304059319293654824702019363446109915425076667927620138626416073548730211418586418299234148743536099118662092266440966281719242161308608195209162588407850317933470918565823439965436238985316514974926771183496551780344649665676763675176562548530617998909670285551160780134623481457837729472489586361338032247248279922846289083224205575268432465645961492561168202217294889174331913761864676850529663347372582130596715352399363554781231109652378701848797696497403167945141509000503823210563345884159107002789742978346021822860903695036187489586999573822099357634313413856319042515598526924092626579286020597842366812128899119423000054310369700209837335533710230007030963899048578404687876581774925777315905116453930667733771021918839467638596351315165023079566772536173495302439089626808352419376540902439384692119156793334541874695799512421942158956704655988841979331715165963925921107065202224568161188136824713885717975045721561779416137929438788866793644518617851395600385225491517689324984337615616248396890611536455220847230486861224704721736711227465143460381298280075687360063827272074134414612135507715038615246302866536048496191648355063278112778747317299330992511681214241525127489050865730780599578952277173228643145200681275511019905137574419794681912427863964362136809250607591343687161300450268949499816505312369090062282038164557542606961401054652821439209064881404447898269517980706854113683244031015143611393310562980554192212051140766583336931177843169107123389341004920669923806507303422894832187514193937203456025127064527819839186898641011959262835798328145400926250554768352530123233662013483337760921776451171433268188395999059583385255091420473262294644178029762236182921035356365767677344461640182817099922654797806598724200039061269874085229531377091521475128068032027516234842422737193882884407875470668028127045535176476684047962918159867383934268807074703541253149825653711978125042388422066903122647326895291170530500113622091437142643439417905386317280107219400830509331761358881364221520546549941688541147769860610765639881694532477326031699590482971556343165752896472173540958344463708892912570273575127685648983026462956021769048337160834004851583396425279298390938218268610654774060442013283209839381620303970061030158281293342409491512030251283218381749863283047959082106502609957008836468502768755239855636260966042260237737616603268711258355811183980957160536664002463416596432708804291934551830857931827085983034221717779320946263301918232427193535591484394423562071348188313356362628756671183820544233830321891337479039560791822459423560861509)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [127825671869992913876596030689916382632370905408206577587548350432755176444376668918916624,51629088899283916315780858408317308077779002702526485330568721,37340209683285479630356,302266581756288501005002261,3464738239794268518103898849659026385678172590445809300697937860896278,16772011610451488073092983231628574938038937115,1904750941246642379113972644357628832937555841351809608447948597040235190216173084,232513542632646774794186113816110428946129193277886203268821178536952512849439,461842574390338143584495136,253900693147267739824006689,37487819466750417217062,534840609507105549177434927597856543912088723606908943305199986216,3464762924171193774727714269325861095243109003251196863393006628546092,372361697218184384223159853,642511599809138600658772494793726065518129,31732093114755835897402,411052931922660649335399995,3070215825937757376390993782347,370025925411830668109362374574403555613007490254369833389856779003006199998030,31879288760580645824084,222465965398034567656089175,16415341244740042831715561625322480507848959578,37192671561571064391264,37193104116044648719970,268409573870074366037436003,232516966478544401793036256043590172095636213974663309741571257482730544735845,1822452069906183584194627413607,3464721778521638739053002608431132274479581812033196146804861967967849,422945897874839277626378847654607884655979949952927069563828741751,28558900509164714169720502517016185,225978171361483540854559363726930716291,232513542632646774794186113813186131961435250332144087249865207064698481157765,232516304045699779346333534752884186377188261264064097431257533022614664423046,1822452069758609631605758142087,28383000809650068068384181613173952500454377106190041820888976405476845196,927947588687232069459068608325215063041869210066986654,28383405259865537590734717928110547455620327251724501696225433096627332767,2466234086612545340366073210528,76735950926670308411697885165700934310487121417098577856898723,232513542632646774794186113813186399570377632699621788096926521971044664878757,3050424501049752415786249103014,51628990840523216631389836236375660686613357933917228770961065,30992789678531565876379096182630058,257527470606111626542818989,252573441568105699873661650736127026863,287133369458513521128449748148562962098,3763492480381156550302202996406,224884112257237610619807416,51629113404235466632229468875411956359732398259313472035006139,374793864665728548914570941,1260185640645902907242815131148271986925610843676157631,233350873161595860199220928,2248733440337309546491374829143192973846212,37635303532075701675719,3070273862641348310004315399886,20609344882262342339394971699521231,18700092838613888949978934825820763025688817806755198208014988955630683343247200429776,37340155633507915409105,36750166096499361031890,308307963849053923833489107,308310325320560923475388116,301054999191141112865400533,461828407164722774384027350,454574852247034997724980951,422941679662467111466288256495592390773670496237992118550145705688,1267796893239991584389442709209,3464762926983629708073565295160684639235480578384947547096275232401114,3644649025912980940604503008987,10385851615280202633383372511422172,45169180348123860853193649240039496534790953400195257272653453001035556573,10385831787685474004658636735686366,7302192384999163925776390898788063,30994017786378045936772819428779744,3464762922363143275649811667161938665727733023760799111156001850959585,10142413177600879592720896381069026,10142413177598518121249085675251427,3464749760737337034540799863190942615827678094174637605185820760123108,84415795567515961472821514555293181669,2080050414876583622656512056535488145139430,2248712171553710565360928662068665895331559,1050908269402537828443061185261500811159272,18421373885451976025779508284618478049950410473,224887063754246604967487210,1257898212762012445133373875948,4090226434055945436083524839150,10304702135972683325216325318256368,10385792179651207171816620146730738,15603719710692494369701663902921019306312885032614352344940768842048785141559141279476,2608796699880891897277001336389539856175250426302232208233735730563391003185293046,3464762923970326579061005356309873086831837761001943245683811492996859,2466237717670549623838492698365,85080734004689179900673186410368116480,6228618651748394971066305800974889509174456477618271037186,307094018911567440793741061,2515714203366354531083875952390,18821509644378770106868639702966636549553410997784100879033790306223636519503567169293,2268149173217337386396398954254,37487819466751490959120,1219712915979296354785216292076574547289876,29856974740725743986920746115442454,3773396000990839734438347646744,232513542632646774794186113813186399744607521880833039084583487334381091235610,28383000809649264501243422096336230437574160385843876841379818030613341979,28383216561632435846314995472591312068939579455603603630102531772836652829,286550102550648480237823774,37488251812315718526753,307103760557867023808079651,37488252021224001939236,1267801731894731082500184090406,307094019379952797156550439,36602375751213432481576,232513542632646774794186113813187113461039925330465445857165207321810447836969,696982703330828668123036808334367241250603,1682719542124155500171612734656839291033045298733601169856526849503064388126119699640005830453,37486918601672763352888,84569626772858768753703592813205777060278434297261956372440890,153831254961658066811112062730285265558747093837629,1904778988619172727383555196554715716349899372527023304203751454141664155238049601,297430878405763596591245122,22717259503954093552173531802117956,168830454864452385740336607405479995206,19125051658788267184242567117938413777212234106344455378890204181760366299543236716364,208709403989753979929376268988227954509,3723878398533872721526152505167,303474179122051077823407952,28383000809649264501243422096336295772454764756198597760404576287248754514,116206272989726740462427489011430346689950989788730196515937500842657961018834174950275905678930487131,1911609144309572031849968478044,29856974723800044570495394712692573,3464772798002006724093462336911937485516442869714299554874421946001377,279599575094914686493734440076431692426123285536136451504917234627925324245877681584026591763244536646881719410204933463752484853,19311151792740029461037665420945400,1047162826327525587200944017021225399958582551609932105588436665548112044352056590607523948543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5965983016127298382413316742173023784154532337376690526619535488572530240277916613873418633716879448306746433917647919128619087773806468430100097555331127259076014373823980093735289371591234813713189740903239425897663080446603390702831920846288445560334457134448055890199729872142643623295925413025318401376596813265896109664735601477836779927895047204903598987282242846495571426381664172636269075098006884020575627171578833781100586710010628439422600051028842072132566311884148861952646977390653509673703228762037636965044280612178136773639795966043821070695317260865216967984992524697958650797136401386853056214341513125117945387088619066387249051634115980523938234208154562853697650303028145165599807101888093829681302611321598618907705958637323626364367593597614011930852648552210478242047807575765992989170475546691208283835154069723989083040392310193583334868535107035881125448738134329801138241468224500744906333558448786502536235772979825244510750256339146942815886916851014232764295069327187288211153524602370624285424897289892775750141009111442783482041618032422915379352685512464069517106857056566766982165008199191242435374126066497285173783609863012202344529728321950398577051184732283923362232795369972585941234839781926011321432935612316549509408545000877495169124075328088802107457786095228845700876294744756592174759372363592414763552492840989202081883695782986131530261925354058922669036022366095720404899059470687466383497874277593907161533979123579639223601733295332396351176367846442413919751123742283700265197164845208219253153280486138704806432328356031146814638167820292362280396611564984742559672170235099949330498128764783977186694982238974435899733989917064177725534968982363500555470947831844348567028885737219904512791588187253210513903359775882417694976703547147387508240574281402885551104146017124819806949587329140631401935132714529194385278860199234971427719618204016722001449044970791522700037441752031959092481874900104070234987834707834675365721071545626267754616074288216073759464660644759929997764128923487932910064005756236696508383034538538103449574977554706805723855180042939393951409755860831655922052138871751777536386854639639377020498360945844854878382564504799552886616610302228275671100020299659886349486885873222714073165445648252288500425258377028500129680040013205641746924128434405944704232118709840708376071332929933022358997573674288670674693443693144347243347233515105586743684833631153887259197398356909262498305511919913722318373088748235476457524301844195763681442110159252411142049331888987059338766687893789647429906189463427771112072842684979401026905601156228934206876386647070832091991897679866243044402580835106871765216129546297889646539815363286391551069367394431086250509798572725422888921865550778721116050215695270848093329125603883918596716532663400984951336325395563583915630889897552979437859902907511152053259579414636833700398310209421257861751312827941002104398919997446538099286628382989538840522310323028917115809306161054169364599581157491251986206738277255125744474864976271775877132659096705419238240036514760414502357138273003645483281021017078585746542348302089465220138829771490781021531820817608392061379674458878957229897542419039673291627317972168743022921438159175542911331355360517527958688165923730139534321501644920229894154789421812911453666018614107930991566627571136473682624576476702717711798125428)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [232516635369977511942123902099016523104364073329111654154852187839407469275192,9367552709828086495359515588845646444318397357885910329486,220050179775927045487798416,28383000809649264550322197368267835592536734204179571383386167314415528083,422940675326108631845021900088792167831440409052839974120252156055,308310325320560923475487051,3464762923970326579061005356309873086831827857481628962641612300003660,3464767862091255378935331087421608640659319211856418687187929986935122,10385851615281973592885236000532820,28383378341061708000747546642767936066059410127207428837115977431585827159,154206675261193696308501428277889608024,232516304045694842832661571134757721469640589212549140760442205361657108408673,1383072377555996124912960612538766478190949,3525793483662492838916586088817,2297839181240535336194228267388,70455412472758985807693058785398696317,11329791356830734733852453841483261337099020673,224887063646008479695153547,26861197856777990482320,299841055298357802517047699,2297893584083135722607916263829,36601619159651918195095,696982703574227486887171208517129172658584,11463955215391910327831614854789730917100759450,422942282264152890835208228176401535720065353459371318500958415260,28383068260532198207725311238258164409674639578636802663935352754218117534,2456293086350975039905994549664,25477222166718015128097689085323687,51629113404235466632229468875411956359732398259313472035006894,379621155166037741365799343,3070244840157410102094338927024,232516855888783927744895205651087974641922377810386681409682520692728394066356,6302382007354300427098120807197026946447847789851171006901,9342853169199761706313970990824384580103506199327620835769,232516966316725476393915804609374335751648451351926559084232579801382462597569,5136292785789204377825255917799418384107545456348703215648549461469636,4233134566412880139990878566975851613302257622150305538633759217592774,168832077457285966951779578219079313866,168827047380080501885423518936475281867,2074467659890801874198526896598601539758545,28383405259865537590734717928110596462262689847896571071293626843586275795,3464734948785668815147095121921483756730078586159465250007053850028500,1822459324789465032247671531991,28383230020207982727552411771858625977680731057954458908282403715827542490,85080734054267234994841383487504132571,921982472073781580200293771307044787971426919417260516,2109692848188682590625582426598,3464749758326684706001474516644126772884593720221313103099226408528360,2129514395926921918788456294889,299847253404458927903123947,28383337873164915360187684532744702065712995583951763415136470542484679153,51628990840523216631389836236375660678150286540516495652727282,28383337873164914845248229983493215519055606403581986491320847992872151544,46773628212527709188357971511901787840576546810361,28558900509164714169729315521473018,2139382855178826843498389613052,15254075620891415865506705872923134,68698784565354902939272745015579827634051114740223]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 81383483051532473355857244029658314418795912573549904358120106558097968013262729991017698475461529207666677391797717109562191326655735826829261564825456397985301555143394909224976802552125744156196717639487585610753801485749486461750742951353730407960031991100645801853332186265856553233358848854789633729770212909302615979863701091159527510385034007529322773749356786624954757728956859097610413267337291058282417576573537426735451404082575728670741655901566659047360730760311373341257635200634034986664731557614376671104171962690686240266660181644237711422534569771986659773197092863605601622749846386056402923263434661818189845971050019865178578629759718587416091153504463334014086284199152959148977821410465629079421450920490104783594454270995909992305168185795656070626803345674053204452137253842170185258907801327230905377711047175112845815284226592283191063063541390067559817999472886012367336710360662781214373555978796631263043096474550169461237992729238439368056322487692293365990911162572963475667725954099818252010032731130787714132427439852433876791033979748070257180581348826503657584539978853841704544041865655062077239345576254786606324294908425606605416164093463161937633962344311858777226018578403538061376200235457576951995903860411029800287658707229480210641119882370789760280539465729112491691678682242168504455651611255689803979443308192385412380268013945534829738034089485121418380129981339992060507378517637758999282678890296576236444930853738665338548040413174316282891095100464696869108222171364728287323893627720383745167566190500670135168687752331192897440613754813985221264079771025379740814855714553563044759184015471847976364311901381944205657163963246384084463138549583088862033530891187286977730718443010244160499323825389402641571815075993442464326349061342987383266361967288077290625061968781743191255364209710190832065822138824147888515215387063746824082398869287309225242695004207108734237348990689109073948975747967680330664506749214388088802449040861151317410000096561445892603011242430910398474655497096867966869583103789099784495271290833832097196603453075955643834821142000452504558772682768067268177693480064750556327373751225447566747262951415686360643878239701003822331248089606960314463948150433276922555700359235205031096039197196492652754497955224921186342893855567989144272407469278780025057708277212609536402265697626750226569949866852451519978684846630525173045635263351397882249695570416628852249144478781548396774839571246866723828993318361928721898000041312665912900631985144829834892960544891869777773892820397462730212190411348809460115450673148409709386765280383099418365741968841538152998901179598053692807381637528482498356493951882464164974347826722247633924579480778338187014683804260261944832758538834860396072443943924126781044041146120892343141669379439777931544760891779305848952857523572948178289526170899971874084840578262443368030151464383198080465817509677721346102545431239270298449464991952499496865161095523502567459424)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [68698784565354902939272745015579827634050846304768,1904778083441174060516033127750348485724383729439770739145407422617731003792927254,28383405301005160196320192719918478237677484358345924847096652430216440388,1904778086202034358912261546580977764845238179879223292735060153038365216157739699,3464762922362628336194531664851272068825112481453731418095548380752592,6302367045962083541462262697048746395590814035947493173971,299840464858430055638313685,422939670229704202240469805007624688014613263231125093002761382698,100623813824792242219490727998124713237733941707666009740430025593862118690777003036211805323036896135,15659902105346982640891904872721289,1531978881757771641662529573064931796654009645952783806487427722997377446947935885370135587738,232516966586375954309300926542299521025067901288438689642731868895241208867796,11330128924918469765279097788010188399929895896,20609384501174283722376364343077849,8578357878746677483441000735381566630975660904769544193313729085351371803919062927928416231926767,1047156361064743884231644162406395556234232545501487672566453811323063494664582534142964968436,4166358338220636231116740091258047590355059345809313070634856209598289653783524160126695778168351719195077771446938971133,8578304909842381899625628978433192396871847414793439998227683096029703204391273847615850919930879]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 455549348618687783138433207095989379125080783477158619760823168894185570702132934311962305487640194082523591913844935157770884757274812855607455248703622254338085743570117987351698789385609188580047380508453697596353974251246518380328370145003425737237332726322985238654711636754673086635345883176186161058949958795337662037640072640354816666097087410840657594291106670855694697871545978215506830952716075734246705898854291528137385738318478894374603920913799190503926234214477845405975243059805799055628528204310451220060263206778946727462778474420549703794863307489890654280151920196889088387133734190263812146897228404418900660859391432499764583811586435524132472740175536708065393416526628390885510187743033130919771815599699520300385730793421294083791168328549904693725476996953178053376835704917186918217603014983531220289820858591760062976744042853827246268480440224447190486735385652975911382138092814359992022754840498125308389636976783521449733635572333269291116078848362367175087541986196379273878460791677722439564180554022713621836387641836825522267532120454888835332545873290126840728279188426946551698776456812562912089984800805537127670620665787036820339963570917413373557126589363198020670253080718381745709388765100984912632181760938612553403111768730632372502019419745229468776205895084258133309666601750973823069925708029389017087061401201029270034534596973205450987365327112374848872555691919565637965370574658696640539136146482400189833800900074314298110908147988022591698221226758638543134591030875637324157217439132307515846616346083585122399194781701428959546099232367259398399534677217038171795485024306789364588112251877931946525184775997277590332539201199933342234510477444286903434528907322584296284013126633336119614259165015750975311421136614366514749384140686188690266867297864463777635725616965476537148837837671291518828785230730474467279104693212534077729349316938539016198887257234173122906754329518266139613200053729821621834226236656079069350312326622381685565121780477258731750378380023346268789789522463576465766239043838836669344015676099861164748219093320804860862791491146537890034968857251005289858612680504950709806408065875171027813670740624952590925092614570310458775265329093190524588845310317066855352056307217702718978148217518282155440744930188051204760498170982438174711150390477071107374428386231367423776533355936599524567649048230797492999752594756429231830887352068604633484534165891449254971244983100567615690210632827147294142611602842495880301532219486856145550120249966397652510153661161118767343921930444708138238272882704986359321245592965636325740730299082005626661774596764813642963867802065672173495687671795747617400007137867032907955334790902389256234217693628346474283913468912856881128278624)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [422943085904922288384798887817630120415446749855176972299134217260,232516303749076183696274148886374353999143235962188855579323041540163511954537,270826244305052601908145260,696981373615975810048128034555024592481413,232513542632646774794186113813186399706511184043583154577905841670425449475487,229723357652880235920862625,1911601888835922722440712465826,24340010752750362510993420037795236,30507259837898603319098197885758885,51628377713585477070003164393308846008541499025750602454150567,1257898212318335824243342093736,307103759801312864211086763,307103759260823715799805357,85080896363065285325252525538802052526,1023691662386278851980721004424172527857073,3464771149885929881681484122083813044709801006823311880262091401506235,74375102878251637408803383917805635853285637125912693012220852022012839410029335523217861654360567232,1219695636015569008983264803557899037486533,2545510602617765359977329208775,29856974723800339592255804840259016,307104350853677382245068235,422944693063630928156046235410763460561766262596856682174584466941,422939670229692228156975268202663177414135074255309212980961881598,3783299521305122770053356269055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 429790553074183178168832639102186884495466465534232210000030380229515268575610267549059057112389674932048290718018537324575319594358217049891021935777400006331081647912725547549115420330941931993294515416847031958144021076379383352840301388007987599454401061869986784934307866245589594109465342378891469490604210847868975653747885822680118629447296539595852881026606423053916792611196387820306520437678001747330267837962622415898181822109549043251873097683157112105425298645785978923990690133353897545315256906469658083381911758930110845278067357849523394699578605670863538754080779937382801018564111435310638153151631755174058932052121558783753088662320040339419032213103386722994737637236905836915300048042473572595117719406152840240174220386240169155376217980324012953393973313096526520905467623308869313387958776699464199718081010009058320368612125685741903215817921427465705113159752248473292669785522891776599964291961754207012859956437545940462633670926655408595004063369939033896286638594637718702829603870805825047117491397028262469055596405005947093409860198689414845780684915156970165101327537251168864587785405062028614784713965788539267055829497204381464006576389695075373513000296104981928280142685890434151051703675269166856997831269238542389020395083454229137760098970291208992296074819753796630163207848407586621266085007210904499782803169759325693468260536881165381522962327096048053180925347771322282959058824550428686024473325188567571960858987183054874134130653148970976122943410183830782854568768741691549427543655027609625632158582738613096449211946921856924955535962115496867248954693666919783190745469163718148026608813182746932594796728260575606235138553122692080406230906979563069209783268637977936047602876715038334689527341096938756916635440579038581517834785059863740840010853093914654371966304508724653871637509338942214394026412318740962329436662285055186006844623953837863183138022419571526129239965492189276251296502360330229680214874811660676135064767556450653689344884533111629430539977603692168439989169788174477049891225221561294880962250953865949533508264418461784059555473887413587121470874052563856803753652169280510600768109997314295280198131497241218670861187576785358230918796632400915577888503053287220567489147878994412846160180953034594675398751498722796597381235458748792077985038708207878572754962882990881565361942890606331839054443417426336841136966038994513835436556903473259906198780805850904203738502855200346014983384978448785342212534709547160752898395106242776082863092353213057871395381184391837538099880008850744539073619877113993386497945281105843969600291106724117710959581009319791300026425507972756590148353627259470760045881413635357934657890866447269635228117441741027302387755888200744778457721723266005826516173510332693578906472816524408407601549383119666614527821143487959511589097264100121449109901)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3783299521305122776650426035712,504140809752272922462727681,304685908162022014688341507,299846663108639773104451077,307103759801255671084264966,100622111575647780501273410643217294471683086672060345218144458138242591565885193955289909173277634059,1257893376615039324939317620263,302266581756288502347181608,51628377713585477069943270044270407399186114941245605835976233,6302292201365414681396870653480083739505142209100932984366,299836037099420410060484144,1383072381937531399071871233595551654522433,85080409535713575534448358878604602947,51628377713586938750057349244094810548658697927154436199067340,1047147903958981950477074683436482195591276395796700033202997962434523467477064353582380429036,5607981589597115155702545663412097790425122760152497606454821770669910,3080149578105474923590410022759,550802340579949393653063058530078807986977064938450796,70272906274668381293102268538337070461002815911562189026923087145094457384354250371900755169436184439,422945295665397525277399563646548088497742214326946260625485213669,124962361131137555173409829388694237159,15603719710692494369701663902945551210511869232951819170016220750889405833515494486002,10514108340327188293738474534736700796255777597376889987725893859220200976407006245133366809800694,1263279692931679371526087973231215791353847,291384920277302867188101114,1383059085276038281790448867158508889878523,1682462373197920378369828871158755859607551]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 517358509562780167952278309287636501027063199623034033172895316478355140978111664277130125175583569888612359736622918529324001457320258925070778690890383489369669506235227756582763743912885024908135443210946069630644919008015786880629461016163013714807038650308702703209194189107342696402592760807055085320402881692658994621787038939715603673009120141121930620091254959384604434761599693306316348244928438513231783032695311820174889241164901440940645480062860279786019706833395109612145059108699416935857186469578284073089308824157062490474962811462634063238953785254934847656586163994922974252650391267434776748033215868858735587258813393750060480971357356890698725042419348763913992300713189835452473887323127270694746382851096102448889059619636531726560663652575809303363329907086725538234191591101434799609533065345200221570140046078457313494477131580855433890783913111834784040163689136697726678235931484336562256110562430426052704453490736041713111494584225996808155980423741508095176010670729196440720395474494308247126596245597716195221892512688291708139220507383081208092365611744510320210844201113162601808430210997659102735608863026385275047884149362763656119678040594540913847458966488099430464624956150356870743810951267482641850470124943279066832581561358888518534442131214655756079087583200818695756261882832591550106961842573783731309452021728465533990177927848360877292653724268289325033056006087384874275584663039331702642991574270010326335005289917130770472488749986721541012082317957117140404403790688726676159021394071245606896015372462467291857940546901630037619010383107154211256010097662848591142880141966700108634700502943169808146854413912362189619416299287845987012053042483117610466897740816303590053747595686565821087565201831381842973572738907389218739921671713750324494812517006402277386370470374006158049490533290790473396326210907130797697975990744392079371481481248446810052835161279003753873731454292634491147744908679560092768121882626298798476168949127833749731348274638570645342897645405566284987596483719189950703045491113071176749928312645277444948325616005651844756804557052033029942314012467944571577918178401741816125661050597292876757567229825486804291697436465483567048187637906545843052306931730296797397553671354868961760424165923848307047452303185195095552437253295368324434933655819050325338948607202102520318065052457080653725613051524853498950412824817272751253368163197964528360027005153635441690149663346210520818441550109532662104502992455474582678505323047263987870994903386356609375758448793331837311907478051030001518454726315954138234872928666956548340670994464875939367859350728100274586300247112053329624184629432867904584004242907855610419289164375902017068221133258362726079250571924981702771053489295196213729463214625998231842347577697399127831493388199662538702087698935060503468504456436155531500003076054788083044)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3464762923166857497065845347112133455948869558398492502895581143150595,8578235629231980138318148014933724421509132801704368777689682460586406963684681303704488613458162,25074475141229562517859897171954410847520127934128781112410307571462888027101095801083,2060145021258005580073203577085,51629088923230987401530460347066544837759428095432049514950941,577740738759210812852592736577330068018700266103189945,6302292201365414681396870653480083745409109119004520493536,22342597011537130957952925901114866964877218796201636020323019374156795505747194753508,199392961962955412395102782254962553317,85080409535702692103018822832827576808,25475964284228668315058909844976105,301058836564314606005334506,1143519808803226014170177746927022327377873656851378668,37488324078818039476717,2188929476283169613557740909038,3464769505385954118240140184848061596837900171272862150506665146233327,13828062789775710001088009932119039520344322546,52913729267643424998925358920659392639870720721230527125527831231609816860715511317604429856145835447403671597564,3723877189607710771740029989373,280497946928776286155485694,83086648750906406657379895811442913791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 304973385266622221270154620783751183695517240908304327573706970791051373150039462935737545342297289769181318572348423700675688140851693917999639100325143752056054201109679536288811678740412175203829361337217426568720641430913006182462457565459187137236298414852372702748781411879819385286751030793803566114130671021382376707295851184339555647782475962520303222265778128147624357238960895829465374723694962705626664062540299980181862255007951151914698865753927812898572774880315812891647746305544070164007066251799775746246208882785536250251565226714938276573185716575561617956100267441490125635036869782473742879277516872839252800640557428201055252051047872149028368295359580749697458699080340339193473419656934858129852362803557389794092922272615870506555971277653102725521071347547408000898374258477280183727256089263183474747062023585746683168094350827834921496901547596595178780382447995945632477973513215820904566992808469735895799422358525062833102600932034938181139946981906102583507078175970035085756914904007800136549752197787727861818516614076055153033588786093078158707334531300062890891158521038716119135809623274279523090834558501747060964860144276832072126823679161754306041131296475115472960336874228713865767943519783320850833347654085284035989806798109883372774763267101115058063071625687523308073184476701718012365664631694414604426308230680339062020972408962112034479085995443811855881425245083901373494044603407594640476071927392553758917470605391380811733545641445546784840855923655387365067499088052710612423373196806179383146617441474253563641054964450550455121544309887656583866502292910240310300451311691583167455960249384118379916774393023847839355406193960892038082411504860829703492109311238435738766495168783982068042932288292979114981094633828174475734799820170509355881722154759570774171053065752763083453389828080049076314868029202101106970108517924801016921179338123917615743658909417844654136267897661661493817148002962921938427525720523234818839404878656018911075802873564263249332118706243577012945514502751618815503999528322315664077225427156821251634485682584786078872437304599227563286249011266889680000473493854500926324430652053041985839095863060452931349967006389106841128247104202931076045457117528317622438267574244838413789841033702404328752896839632111191166938253643800849441653034243027804109181592314657296089710920158081327140459540544042084184409703857271137957190417567953783309598346482072345179835994196267641924586907765818241139452431909287089365429944437501333598966565588247188855661784631493759494238086912635701972101596612422542667939702085872614008824471732970972187096749646602216779665137712013680101200964901382905931114049707364844399337868845209231213664510588858326335878764273807829547213631824576951921945156097387328991024540196013800028002501953508282786754532990390724111489159805220447838803227549)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1350402616338675437877422097699664854397443,92966734038907238765969652848305457910226913629967476683328613660148450104698761916390687297379643920,29856974723799454148540266781782546,85080734143412216007620714575462937107,28558900509164714061609924083757602,96247610126081756652528406188982051717935867137537205830844023466740772865447706344567968392747823655,2971186667128732985183248462377,2466271569954772120498770588202,1822467786679834455706182005295,211586961295182409473634864,3723878399419406447471489757745,265991427100954325498573362,3109856503562993133414639055412,31584104822205691114037,18824057038719933631408865756590646,3773396000990821726650061566519,51628770125240159125727538472569063366913235001293541752615480,1328605934365413116476380148098969326760511,17083372730348448375021613381320270106566734406,25317308752757778597798351945938383285290259181303027193300021174596892401347812602439,696981373615926283982157780998709385900616,84415795567515961472821507958223417929,85080409565408418376039506800398021196,12133042815827785082950561706269047261133058642,2060165572996939028769177809491,295012731600610359644435028,33832327020622881016240913838125653,2337507670653596796545680421464,205376111140952779758549567686084014688,168166409041498841087618877381027508834,2416735833167969238120587768420,379621450331966111025312360,85080734083981415483359071761817645673,37488323869908682715756,373576822332854843019670125,769322778486989096850203937189968688633527798371431193,3723878398533530386368936194842,3050406370851734953498916991854,3050406367162404157555710800751,3109852876785516261938224771953,85080896432366957934715197171088929682,769322778486989096850203937189968689101919753147265986,275661653156333624854229955,34535655960183509005252,30107680711777067643845,646734919404947560043972891909431894609104960956858072594028573643,640152901175662735875353015179202492589174017494323753140634137548,659898955863517208381212645369890698648966847881926711500817445837,666480974092802032549832522100120100668897791344461030954211881934,673062992322086856718452398830349502688828734806995350407606318031,653316937634232384212592768639661296629035904419392392047423009744,232513542632646774794455868962320579187227241921266948191673203687799474238419,232513542632646774794455868962320579187227241921039157552300158939850082792404,232513542632646774794455868962320579187235218262896384093054496700171478643669,28383000809649264501276351191689523815928999340081794826203794201742324694,370025925411830668109362374578423220573119003021085254579107596887615678788567,28383000809649264501276351191689523815931595567745270268896249919027459032,232513542632646774794455868962320579187219265011601318179535783877499718906841,1682719542124155500171612882956297840224390933306998305534200707415439595684692088968290907098,1263279692931679371525645197321452721189851,15253956775020424180203468629652444,232513542632646774794455868962320579100106980459104355375255760290330506834909,232513542632646774794455868962320579187235218830843476748702935505864123233246,1047147903958981950478289552604214406922501562708052829307822565989551631309165198206114345951,232513542632646774794455868962320579067423255369539970723482317830051487429600,6459195467241629028189130727619554765609218838040835830752909085889870222255311440137259503924052178638091233,36602159508052907963363,2786699488504505028417314652208094161548966346199782371315632668123852414068241388,3109777922941762106782305301485,1904778086643813575990997152037997470361539630560002735702818197403088041098523631,3723878398533818651929459995632,28383000809649264501276351191689523823907044860269738228913365020894704625,232513542632646774794455868962320579187227241758779880723086687433292370818034,671417487764765650676297429647792152183905242357631446091545457651,645089414847626354001817922726874544104181468507494168277967713268,653316937634232384212592768639661296629095147835662067594710758389,666480974092802032549832522100120100668957034760730706501499630582,659898955863517208381212645369890698649026091298196387048105194488,671417487764765650676297429647792152183910078651277772560987862009,651671433076911178170437799457103946124117248263674814200804553722,640152901175662735875353015179202492589238097204239755157364290555,646734919404947560043972891909431894609169040666774074610758726652,15603719710692494369719766864194192873077131205808859224424384773651111001014577738750,232513542632646774794455868962321203711559246196469138324517900291876930728959]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17139699858237707399694606474561443267723601143889813856767436809987013926479336494860727614335874279122198353231572727411202114607768506254104447214902449798244950293637138737101332653001522925431698445924227459965825198341063950716040133838891499368341903393247799888954228942650371175129931622598957888364114478478051067028181884576144562755575885516982014189544042624929841668085611891723141673200256096304892425538540996893387864189222505980351122335303246585272390173801563205702040142775479769759788110920564051912401057793701225587866036512356039291809295346993789403250376189205561527299215950662289655345882415185504747676738713829110834688295082628815285258927031876475001197200608010147212878171948553555311690684541796492340039158657204083499959266489222288290727433372723082202080109816815337457946293781991938999462146712860460824935115099787984783380969838992875198013871559370535312199663263515084392206075601454695598516313598784416246835468509460256643502567176805038207569755387231950258047639276496854930304353893545265323656717314903356499393103934066641942707052321265805985348977568013944930721267903965092760975106013852066003983942059346666881101218959716450478331409810902766445833757130822838275731879033502374986507421283957756386189691669756427150810185477489148713463293146045540042615332190026859821254282585360767030200346548924409242924612639257583309440644701393330400671816075138210641833772964984046657324600021827537182439184122421135023372146151494463880017137943444022349979725279536574400092468823079859919870029313819677929263614024040344256658278870174574763497349863493103904496163445962147860531768579329946531970132553935404672299180350745067497965704424361654780896324059600424350447148321771926579115924981950938302442583468552784172763513946447885488551108413650876270064039712781813085499865192239064119241430725463286541666661585034745127947171594903725694475112379884542234348971105176794033659206868602482554243341729695717472112294752773347072249173151016593222159726811270089228037115546354102151731342348061815889788008321363231896061390418088164924011771279664496590636289805651838704299115215134460466965533180523941438040752411307986682817025906001165312246072876239062923545025494223443826036427413971675795975907291303749183864873220458825388764204190828841690605167863462366739082912246273910529726152758744219791277350057300265691504123568485667032060563060072568703311569170007551810203021040530861654753899240010521018148104087230041808344581666834938706295590447417319580122538360088041550088650993316925403038623238020234615654122595431057794694555435276590095704151591107036261691857666931256296259626965331240830742313835834413024733003649727323411664233925632344702542410930985758192823603123161594883953795003809093619272978817392249393879681464406377148275923522103309831760769445713028547117613984285342512110546331026783807204633005901407811953836662077767991005785715330204860910156462656557095324778377386785622608848029012871963034126882083748929762892129293990305494423852234648539481428187562800286101669021340704251711374264205882015373710103298538055675302120244602303884150409268770839491030484671525862568627066)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28383000809649264501276351191689523826565825410007309658579931094247945216,28383000809649264501276351191689567387362062959823264698462279171115234306,28383000809649264501276351191689523826565825182216670285535183144856499203,1499393766106204932152736660360565125996625834775936041442346519897358253024361835363364385797,28383000809649264501276351191689523826566799104357468466139186934739907590,651671433076911178170437799457103946223160911820900957566826460167,28383000809649264501276351191689523823906963839593017850599517285725123593,1904750941246642379116182478539335300626643816474574308508811834062300322690806795,28383000809649264501276351191689523826563310163425817478402613688112952334,1904750941246642379116182478539335666180502677566312533834065520883126613012919312,9078992050567826832129320540773197401620603340433210869928579868011750154618175894657200011392018,28383000809649264501276351191689523815930865460430332839048072569320256531,28383000809649264501276351191689523826566799173686947845300596329139155988,11348478276233793794674031103578346523988750313511128428645726611525712001076344137161208290751510,11748975845468964435123097673485137547887164465867768295580438038744638110788265205663012827051032,3090491791108127270239056903780825206036382395081987440764659285568646295864521754,2080011867345974132076659447647800379880476,2416744296976998177245586830366,232513542632646774794455868962321203711559246196469135905928355253279651771423,232513542632646774794455868962320579187231230822337565924067537931764264481824,577623727997456906273464186242023173399889298016517393880674743331,208713946784002256839533280177427559461,28383000809649264501276351191689523823907044860269738376577402802896188455,79549735483021384054008520441541009048354599003994056314598441,3109834742898240070094595470380,30586943388243852857990029369291821,51628377770457986588105445762109215030745774005182208253637749,28383000809649264501276351191689523823907044860269738376577409400234554487,28383000809649264501276351191689523823904367324700855892613612424417916024,855683115325745985254802839756113375318845294835605628777302623448680953634535561801445023732646757872768,232513542632646774794455868962320579067438543682278959511614943752266719573121,245252951054120384636087392799660192899,380875801507919948274840219231329350890026579222945307669519270570593247605892,22828264234593563225682793587654886488714282428356028088295209963918329433907114685577,232513542632646774794455868962321114497684098527988477883732231980113686967437,3050356800613450082207563691151,183030554718512176807550387084894263394740829175802979567491468272598171445864446347719986,187009140832139325450102216826500661681658072447005210159741457880276289041045217815442864,422945697718682639628789521648168409431787460776235238324853552601,10385792165142769621223325504943578,33832178442429691468968392284321244,232513542632646774794455868962320579160004653135430022629385625068668824663518,577623727997456906273464186242023173399830054600247718333386995167,422945697007496941189543754845847598124308545259550411689473357281,232513542632646774794455868962320579187217935783605533263662880074837484778979,4576211425201862118,30992789678531565426005931521193447,270826244899602522196096488,3783299521305050683868794795497,24339961177118580614623372737951210,1372170053591584964204777870003759899653614,506867032645798920770281450286266509183943588238193366295362582000,6302310171625420832587507905968319570737920654318681634289,6302310171625420832587507905968319570737668452739548886514,6302310171625420832587507905968319571623544513841834931699,51629064382348418751509451056603644900861819182465598109431284,34683752310534458979829,36750202129710532736502,276876482906941517497284087,280504588657459513487668728,3644649025913052998198540940793,3070233959382329738054484145658,10385831787681637027841506108290555,34156647478486546852598143961937404,10385851606819492837555239128577533,1904750941246642379116182625694836781609945035689518633536168466141763778358031870,25074475141232764968611310816025120005209522282621086582124550851532314562743877514751]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6511449946522908086840034364474373350639555098273098827508028636750205573594681222121542572373430493361727946864430562271579552207734083017025310390772426815874803338769602141420046430974711543761008297315333816067238403453819593760476598473097291346278697841289248748673638352394460108202664534771143381642662222350380303921225402478991641042826355115613318966954407442675272923019392462258775012505708501583304728061000524795138479768998100850541024118039974425874704725388338157636891982767241586948790540017060111869774200070076208688111039361992488389076756662824869435685841300255207223301728353903163658508550419483875239802228415910493818820157813934634962541161264127329500008581324128002913734384263498175957408710284134306087329697702765991673750830822461026291527769098470919956832290011218178716206321810137005385645140423427999265726090885935896390259637255412459781305263733383460392072827430048543633311928017331558933341696076471539688062040897712413212431776493542068982325793406012090475784833423512696909683215549420585424420372989050920831481712786144217475413130692510099742058741357721097575953202413459613225903235295071448398828504408030076230682198800239945085606044011015383540020752645001229938701999998519420933820344317960679489312676456875436797862150185684929839773843023193440490518468785963043027982051278097225898573193103329141660718437255227366014178478930112361807209002461706743401048886914221103522050831835114948367606378736225643108842565970835933589158618201569259271107920030325593039644267204982916959236974510756240797642909815655223525597897539597571180138587419675627951682148657266082818401332241068885745152471280885991294373819535760345544497892736056543914225214404569583411134283015504862272936236627875029071012771986589337750303293946895244160075951608175668186792496057217710238394189760077255731270864372038104283761239925487449879157179260280972198175915609309683592329045968158458685606204224345158620694151207836176890611828707249128410480727250746963026242190643471241848623203800028880833725918936123505684633308597797880917871494907600012271110005133561660893209951986604946096338570567605029088588081779552265113150075637517672616159375795427471019664122901982841353305889531754184993435267202993199888622035897521544950826533536513514505967060068392207075408578354691599029041685299558710797574925473200371614159323030393087981241201158261930688618187069030631012008091821008770930049782997765572897762474950991461097536603966071334909394297546602342516433955373504485134569975212267983543601358575217497646363650266099573128533123348825409878971702225544034110427019439961579470021850439375614869232068673544185103559883427879138463414219469012803023690770819423557451835814851920847033185217516807371256603201115825341141368049662786730177186516270780243103976854502675597727670958018120472500596500360137197969411377312797494341681902507218771353145159621100095894273467317724152722315841808306505787627948633639938249256087659408856049241435770722364863102263377089414413058153110538113411563815963433293979710705486)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [85080734054259980406329507454762235392,340173277405335086476722980005870869329707805932590621498490261872298395743747,1385312289579320531576419812448528628416595497254776419510423227058449608458512139831738512900,205410100356952575704542588251501201199266471350951941593530359787087927827607719287862790,232513542632646774794455868962320579187229236736588495901389586884928863352327,3050430545678850488929169847817,153552027870888401300796938,422939670842777250028463005427187088648792528393430166069476505100,29856974740725743986933940524135950,183030554718512176807550387084894263394745944565240072368292295832645664451061388668974611,232513542632646774794455868962320579165446511495389126365436183350304776107542,342141060322854506272470552,3763488851832612033385630971452,28383391799641272472309871502934531577534641630515323947620029876086945345,301058541290275639657805380,422939670229692228157465922711979908703646238283034630241545107027,2080014540567569833150925644613477519570516,165506330457177641579229992759609931353,10304662544862787635142154567595628,14929656102436279525083733486220911,85080734083981415483323042964798682736,372739802503330266439602319539564343413439989119802030134587707374523963455092,463037331867347935726843530,232516745528293262431707900545488206364350444501047149142448467393289102210701,1532004245364067461852149385136048462123692948420182933415691305272364313783025477317703579278,51628377713585477070003164393552234949175566196650702521251509,85080409535702688561225941883231549112,187506463846200256586948827318215650955650050279353378156844038858643524483934985237706445,2816296123794162519476040811280252240239839071393831714789072765938943970342352592,70524992486200782791893515200403143206188139230929,1263090130999251366400313071143965938876107035442098963287417457268372792017225270092188694228,19797969280835569374284606631884501,277154422952948685914143639314405406422,3783299521305122719464814524120,1257883702847082989287178286818,1682719542124155503790557410366674578204970591869395329818442044699438717197553354019578328817,135287524023172659160633691262799462700197149880404642295353971979689197283051445135095542,14050111999966381715236237859570050078838503164,36602375933722696136446,307104351286022946472638207,34535655960184314312448,19311171596153290128352622249686787,51628524925955447460556864765692582876717088688544277819832070,141255402860090098866498278240561312781402623913045605757098214832462021645282934862198538,51628990873446097569697984019550716143058494850659607970592524,189993080028249189797725738558949755156152331077941613125554589786308959169189105378801422,422945697718667662525073331675607355415812631838226015067401631503,51628377713585477070003164393308845994025682255097073882642192,232513542632646774794455868962320579100090362593950063216261500119469571323667,232513542632646774794455868962320579116423916206155109462503481276194445473558,28383000809649264501276351191689523823907044860269738376577402800479647511,1677075682668208464557948565369922405447453,28383405301009780903348152853044394022560177921320620258714146403492575138,3050435381382128947448821462947,51628623005671524557487092191065509313623302752054645550757796,1012801294090121474262644249982644925151141,304682366927719370751424423,3464762923568592079976552396256448326054411771929328952226743540004776,479959046480780001218213802,27452034149688306284461,4129919103461084667325418223534,29856974723799011426673701659522992,422945496459108248794452606537380272497967584406964626349844871089,51628377713585477070003164393552234932247799736065186125690802,422941679662470113757141818877123247880280454144011598904929040307,2436553755900015493228981958585,28383000809649264501276351191778966396721587557909584040975604605606705132,232516966518976093266492152605923000980164918578154243624740679064086809688047,28383418739834652782024987399506881846707261259574382177645464223470073841,1904750941246642379116182478548326460305369542323832919597719352808438072498468858,2786649733097376846060891948714045943159527811687336830193336240563584135932426239]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4540772743663447838680560750022432010488581422933719513551685286063464960952999425258883756200753631408292570293137360809774734071480026698955905895030296853575351420651712063621160583049992641009320613891151006946729582149620585340311616192710080374832326239189764752782791588473046170765848876432839096865667858266450609384461856406049075090419281879752946398224584521643572801323934078482279176595813611027476016906214299081244572607579301468235154695050229992013402347885994778106682772592859848123635476676776493157402196178654554578624493955479434766358944085784107506967298433259345846748228210205152467551018764139005862001898064589116384023666165455737306063738507000773931856917591295409782590894989357935990352254722162099315362731595089756156964129434048955446199046064458869264454296585087604221879715946074524555521384647881748091107770812030482043720417393343980578899001963764033605512082757095721517932841446264619482407664523818095480620174244184836040972959218963383409153565899543908286935349546371239116709320337211577802049772301033420803176288992841907924362214651195698543099885720008557018840626665209885549233138934422699714645895430476363986305143424356620886823541492370498745763240277603313038750724406778584211040328704005898711865752663236433144398287301379170914115753863392000498568555454375935809180507899287742830078443249833875094869333959468651004702521534466651398582252614752483690665682688075619738571925663577789336761944515704027724558683819817003641693280163946939364168740949161601260978908941143157440455986008527235368683859593159654604971491362139308889484084138731683153299837924446812809542007350175271230458428945392507819200554974388064766384646216032244446921084114028505644146937669979599979882720597730353427329528859827249098758015849726589861866851906956876278688383689797726484824078807115022928733117992591447521950167238901877790102044464103306805010754669404254288508443816193822517254200571887480739917130108309165177196427663100995102039405740160668569061924456393369378402203526231994659545441886350186713087581126166079860286984075799492528849823865155959643588236631830163894661377827972026631865356914953486020499159579742715905872705770205038640935992018137066733049309402594691435210588286154765695039130841618400799250857628320210130815190701300291538481194355301264921952056930791113352849403860410262471822419289890750345104378442358504866050886001974988977441661454075048657472556004024925963029435250742700458490258907274111691701019414463894319811512440953480192705996853501503136526766787096351729452855465233783909339579563247375248155471731239277119496445160240009432103191830221403233106837735393552826757821096814063408644880094930395656550779733793296704620362091853255622384843976659999892533215166608331533227495288701913267972554324751895515126528815687719537863173028736290628357639845671529591904183359041278170878449570009560802216477572138074333728084854235588052093675295968570319529236894711021372066394260601682544453429267613166989777262494144649893414934461835285529229930133472195094)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51628377713585477070003164393308846041182496083270402604546102,85080896392775852466333774888106899514,187009140609790469944793445070068830115547401519228213237482665231006648023987344099129403,15603719710692494369719766864194192865037221727533576528030700588314887003308468353084,3464738240799365009346336443564397026964277361856598180681428654897213,2971186667128732985179490138174,3109815400085126236027799713886,51629088884306812599579994152903571256892266981944769190312031,3644650234838872595242509940833,3644650234838872560057064110179,422944692818431650387718142193251416055280865565825908506681948261,1531978879875403529787747902014003856306576288790424543009154135810236939256233617846657366119,13918337678826138737555541593813588914280830527440111860034629187610264121871779114285647386261614,149212574642646685140984394210910446223010653388799616976700613204025258013735949047609456,85080896432399606901702925328810686578,23071979748529482126742057750168405044514410615704794047113781581309204923383073224824,422939670229692228888305982474503451444842929280157072162435807355,2297839181092961379203284514941,28383000809649264501276351191823567887784885602855145262893305733349390463,3119708038295532744567067097216,515094554819251076671575357304843854210486091706171683526139852929,696981374102783342633197795423546388789378,232516303816527066429064296467870292270824223915831142440204385485227501566088,232513542632646774794455868962320579138226581327872364851424547643995254306953,28383418739837063360742849814554283862767565371092901872205976636159703295,46493628113759759310893581449136883653567697698671066763857106025969891586,422939670229692228157465922709986066521793516021599844259253729578,3464771154908420520425317999562021767838460710981800714783475667056939,85080896402675740247773828800002210094,2773112635984218767575747279161,769324241371310744345734171604585829046436912359192896,3464721778521638733065960838840205857027662121670636263695884492224910,442485446296811936375323053,3464721778521638733065960838840205857027662121670341115790705139399120,3464721778521638733065960838840205857027662131342928264328455948351955,100622111575647780501273420595425489523000601710249250088911357459017911053794053982138328255664634327,28558900489821458297861330671679961,705661189089012071620007641763921488329150082758319363366633662155048778261187540928150975572092313202199537387824783682565160922421537393583951062337993198,16718843527814954847677455414717518377130704931359927618977542219598733059190642254127019286489196787515933201990567016473993649217223167]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 588055637411147380860877646017964068172141961175472633054241843064663216867632279326396092398226137233051836978345751863377150646975981633957970393574425824954418080164741368255512789642906658604735061670160923387423356229712744414219385359398690666527590906884441116452024172245528710953455270983928307211254147177904165904224139644649860568594746179148767127525773919328352407316328022989392310838518810505244546100894417762206173455703408069989988022729419023636388472401719100935304364691762726515400322668988762173463458310890894376909457452869967718085697809060804901272019732336559927963592897886398673700373185160586177651479502900447352019396958692639427155834054580987970871171429525582159333835090494405744706502607230572538981632745999596413683483938144555551676563652737456317468893943733665269837644014494909986919260940752202919939315676709636667064608787533982076690123676640621318116925318087684254863525184371996768248572899544514858203871699914502970374297722914940123317548999068892842160057783583821219005525982577316538228430207751509856918997901673089410254675976512269726130135317101251152070139942378725034431243531656557177939181050707101079171253008838974304797589213410723380141103003092417077937690822225544900904101183844215981740605750947925428356287768477990886864306780573075335126549027450457192146380383033581555963478472209208384352594630188161372174974905253092778325039755395789078405957326168546558136219129076586347585729337279531222260908595838554179959689610169638207425891949129986067086302767421172082263633714429787342337821644598277413108950192343689744369275716162956869982014793213257557267116477086588881283281149460263416609319069571827522248177927766264386768277779622395429670204175171299019805870443603432234809889362851348223283758670791380643472160449809338723774476695322750017578291703733983001533038253436542871935412472698062862494261488718013052943097107679356264438345093540454278667079892476046130354791516561502277735339856652512270041299331406363420495235944103271601011018872708933623428797302497585166742855530796752648794022407534100238380488180048025261874638058348823125890438191072338467616519794095384882676349584475266706478023534412410578793112257132208427635694104643906779567579294481702738559840543626465599720461901198149979798820402140972198141764649381962169769351110473128005100605088119784670057848685194486581044905793958676099249159856716125864484822303008942281065810687209940526437559319733356102482368742038792216515019509079077214190351493434983057540967886920403766661840869396443533681741378911991049528456639666452746795501168094955383144594311013823708252215372140577574187751609450275295235320020718752048307743838655061843359941313334529163842360996815153427416196618557913449053495133599960574222418621606563177205414297942479351084420122941614424553193988688928625304363235342328818465441619808202352522392948917274484)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [422939670229692228157465922709986066531697036335882886458446723792,28383391802932281586946293988159267678070454678155653136622897116654877393,422944692818431650386826074271026477624711636820548285889907014354,3783299521304600310704133356243,37488324131594597612244,17526121473371511968435389931469526,143573987278232572819075323381236415192,33507709397909322960942432741178074,1399406599271615392052491995259055976757980,28383162633512583462580806353979896910397191680912955016211007436657801959,3464731657776627792389195096887957166133605266901366882500365570554600,189001529928557537907995233232827574146985436649331578067462550512991982312375426700884719,13827512927370218150126464485078673905788992240,28383000809649264501276351191689523819252069329544084508463311852443187955,51628377713585477070003164393552234957640555691147131243215605,37635519740046482914038,3464731657776210893733856763664971889159344782483080705378396891527928,422945697007496941189543754845847598124304919072621565341278157562,232516303856975216162116673046193218617468986270483481564143122134855918566148,3464762922363118755721157902175856156592151125657643013151484372335440,1159804610209438575586468366589166977465266,28383405259861319206705090065999327427250958387505472514992645782157147135]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1069431257995012002412339283439526237301996501926135033760417615380460611152569688667042273832598748047683656586942620314493575346657742674524975014340031101587086939674885744442679685578054387179949527731299635490744389278848284377147107812862972369358192360296530713076716342279998932415627530567781680778741010765093477014000097113892704914510530911345930879646011637992083327109435149319455486756843965872147944033050182281198394243729129843446444416868625750955665903940922543985078698241039443408978083285569243077439697245090124583099354756979272371450767690489457887387603261665204279209587961008878728641995253295128702123461358772692695285396659776685853009783429754469754927200986589481466160009931411619291363519558180687130785304663816516942051722743096955663944551755502976523992935297738741806189094869692868824307009694043921425912800204623125040270876019374713574949422606172297899390849070218166826158735339330702972996286432427193700908780618819040273368437806817505340573013190698496305894921153746596118695836137823328634112435446062023979374074975121197163283351063472466209451449371059807323101688678611536584757948953564023709496552724089484941168175467360749907335349676381058262186024399538684580312289704698138925746320065121586739382992663108031811249040235211155622914000769847401627333570254917295646191452147004488696417098776324201436018174985874802804004926611615890766051177709285503183777944620790533727577557489535134145157239589751023062883698069981626209113880076942386045056085201953699865463739738014708838550388858577533997626834523304092108320008177044294494631865863823037780171909412767326938093007873992037080601986604613466915162560125385643799729074358581390782754765941312726404957580441553379112353439404032880836770795071854388620072591277673417889282442383594698412469615170614945927019816622158894674997203617905527720927118321354641911967304669306870724646172971987672377802778472402170142326919728239837554546248633399836179815980124365605062110479447054421504863397218795849425533970913696666001886739947210552490149263810016782997177981214565235024541284581099632274497149478182754529486134636467880763091259320079957660368181765712870086309232190097156477719502969565488629449495952704837995388183622046456865701933886845719566338657860247991220875197132112852603959104387680711488595029172214384669641919451092853107189408363956197847821633602106181687589637299654925555688199026060579160273422704500760430140652185252315228405245920826516169838071299420576048219221945424012208215617330992572371383687367421639691987443624055408281899984446769738586983757835541069911894518916270799128939647067041781486985197988685083059822468822428849350074289630703369583934397197040411317013113488726249077595610633298996582032296409589244073594850471911309654262708569826844889)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [422945697007496941189543754845847598124295245894096335727665888260,5298052459765330411880225930522066080638312784771056713391478374054917,1904778086091606417363612525982021670959575552640530248540148634822367044894178316,3464771149885414942224742439697183523996614701145107198795357916970006,28383405259861319206705090065999327428580267631780724665929612187331771446,422939670597512111514342864852586457184550852931240490138493959226,83086567591561058623177678062009891900,25475914766627096899858909533486143,10347234353145867193551364678811368971273068843321140767011591339385949524413952285361260555582529,25151356591633120091309050243628099,51628623005672621085128503941805378624890768871989894607813700,51628377713585477070003164393146537212901788355458211737517125,77103986350752824675209187641657506887,307104350097136416519601224,1383056429903547375892575730292076900564043,34805823226624287072301441459665996,51628377713585477070003164393146537199594749758415724354485325,139587412920971526744002568364074438639161967623249,1682719542124155500171612882956297840224390933307578157579793284853936797564867468361407970394,11330150702989952705340759739331250743233920097,696981373615975814883241521659121436212322,85080734083962077393206224299293129829,3464767863898741826863821285377229294857312112544974230934092627852405,232516303830007035745122860230109584818372396235671961216930412546635374804086,10304702158946406833266715662990456,28383337868228401173284611857028329750119651866201979743618636449171389644,51628377713585477070003164393227716370126892271979625882533181,28383000809649264501276351191689605506964067830006490891348847405988363582,275661653156300639505399103,18421450109367996951436727452038513029711052096,310731423965091317998468417,6302382012835422254282710345606924152658317222128398024002,769322779200710956488963923750298622558599634983763267,422945295591837739315836898442024361214971022587781939622065913156,28383000809649264501276351191778966376117742208002495195096531836322725196,42076510451813798486935337697279587363998987956482019368553090522738343245,6302385000508315467288020217286188950179614312225857355203,232513542632646774794455868962321248313049643257606475418204508627294841781700,3525793483219680904740319935942,3464769509805156351578120377839240530297808464294821801893301381938632,7009756080748511111207344863282080770611980655293281310943663091291594372174115322275019044890835635142802891,180778901966335336432766123492327701964,3109858921414632362676747091405,51629064364378158745358260419351146761510272463234159319399886,443691419682479692980501967,2079954714274128687559286910703878406127058,3464771149885414942224742439697183525943726023095668352145421986184663,2592649582979233401415842306990620038646092600940012204510375772343166734032046953214678674042114670487230599998840225279]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1415111634212499209813377528925949573278803802874158344161598415983278930229319331287478998197512089937190076606339021211960672418158128941358205616977749440810215653436514943716846243665410294242995738202202439600176792910168129091952241113313124818129395198757346472133550433239215239694603414804531965257129084728430402599555402824810207098353163640186104983289870406777986650226914375861869033264911077779478789999460227899501159315244107859604784558259253964930277402445832906555241108169196667191809605350868766158461827069031723371654095001709119454297267047351676433433350275505836619349599941516139573985662145123162216720998777582609846602609551455051926986482985146201394119492030083816578931449955921555031117439177262112798755306059292349692251195033384624087571970991828779402185595949146001076694442569979986170863281120156111654554742228930440115110954079244140352110537517185486752012784450134483055588409556043553507462146410922924090690112539668286649411664740931431339215359384593437945300817086846422598181292855356332669760374709438091503233420963369739162201680931064810824884927709241013252075580433917388693242020982032995216934873569909177201663191561852102832725164497168698072337589992328805104745665368910127882707969850781297257962479168292265794066142308971950913676404374823696923463806753777660719995129786162956300916390246607089663419050960297517466836649081002795658720554389714703448225850927876120040599253016488517936878077741709241455762985177240979699273311255260753688717544005129132818278200917400025795958200203303363855433909681031861027654044137355465240150386050919233956603406748134182202238252113433437953785318516442232100333508820159031830764049371871717899839497000165889521098143131694308936537882795649490102325239164401022329012848001306083458655144430898288024920184227406311667314605880215413255254021865522618252809469637272121365894201677857878396817466100226720411030026336755472186884394333658287699595335281550294655301136543982740618086725982208620823904581009577797038663026405722612931767749344593778208861881194985251086456813475033810129054806139874015539059416903815175277470148615913791535809543865740639030564305469753507282264124332644023665432374313204147217193604786406842901073136787569138452234530568963279757304263279986833829835276627431011854895293001292490748257604557961930531411584142719559952566113433510932483212393225152208717359994215163884799971029655959289780872227831298823381998268919022730808098693036888870576128345038865232744262545697866827409759518060369489105744022645586990568867399623758329381293469682899900009943874028157891240624740969937743138048476990685603141987177668299345324589392748093333488695576041261495016730025958981681124748209515505255588155358150314406559853418428746949900965997738624301177683182965647270215670753568088932600941037836317485583887093341676120847785200132981056788326654510073015448075242640)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6302382007352962213598843736139649124805558297337691127415,12550186926166345985437152836817262639229936839331713254150234099812646086234410827169625848069755,187009140609790469944793445070068830115547401742311907083225813150391734177879776229998207,18700092861235495108142004399404120123625909972741207846723321933813689007674152468096,35122845267557465038848462087473724371746763289044540101374726239950783885102955064035708268090280028378034566051451050802834,1694941757982162416689223557086754109190693760283833285616274088583563007666652327812757896854,18700092838613888949978937035654908807714306095195868302550194918113514911514241875609,28383000809649264501276351191689523826564689426709659822224479262455217819,232514205685637643504234124554599959183467867371906944610909635710983523810973,2816403777896665298674567596456104131410450514612401617066015396363087871919537822,79750602738553757838451265703083654373661609426195361162673824,24989077542822864854470062235631265,1047147903958981950478289552600917572583888925822922105993058145617100436989800989639685586597,344690773998748902592529075360321584959907888244146125199499271919233842232999,16415341244740042831713142445031170426273185449,15603934648857380566984774115320324415063253239201044332850646088621213911908468407981,28383000809649264501276351191689523829885893305732977320680744195679469230,33507808469375222360948313726893747,24988770498633535441572496197598901,28383337859994651330105603398773918340856374702901162312105340440625299174,51629064364378158745358260419351136818095406132917994796629795,84415795537790888402028072233670950697,742384380307705894260981033859951562536470601438510903,17282603823243938782465081954058041,187009140609790469944793445070068830094594218054088765672016061707469399060668874694606672,51628377713585477070003164393146547116422102638509208366235573,51628377713586573374648020506049227135257052302855755321851830,15603719710692494369719766864194237778081428753288681626860293093180764843720693301198,127827432643432424599188903819577508612463460865612654640354363848392713575087847175405542,127827432821299026759001645982187676033270622870970924991792071638797454262649250131001335,36602375751213969358841,422939670720111754783614033416932323422742215030034959149976272895]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 70300788401793356005156517472109993196691843543706305608129970937124679502487522996011876113999423289403549280879090878291386963514042679900076515987558218077127252644480408834589890403530878691591966657939643615379049596070084098889359907983778894887664068928401723498994440483951685257349449198173936269551880776362770138548179779891118336645915153305503150443694055507275962294914690383744031484938774381046815067749989568231533875692197574653044958922414937725062691173416341317803858745840278874833075963137391281378767796621771999773931618865972521086048271136815514067443733044811904645352955562817764150379716789532351356083040643712258361029136871499572017231164204735699980308505178760874583877141203526503554188064773807091658901166722873931888762084535802515624676910764383546998937349467657014180034170509969811597303420338681215997972751688005477857421918661909965498685342968148735793553285003084833024154374517943842004115147753403463066936294371128044403759143230092751484695351793788907535875163999901588770528786697665858292465430773022605206214445091816034149416421425054256241670346208763450001632000179340229176429319197437182309777185897852731739277026334423528000198671432591616181236578466296060035032190677385526839326650090831969595038285716218930264743907129271691865483644547217884501794149539005919762387475897786669408136837952342028440518367045128086163154712726632237154548755417074037080739904422924836241627474420174328305074050679252595051333483902787675235837584257371241732301441868839107659269562529864137836316405221519422901424787906245613617680166731724791533290918571171493028410300774630330058098656999149828504697006952203937412751745169081858034412625579957480874467540466373343936627736768368588973468707588084260551311165641637473445790296519606852180892821272196886511145905206779601701817904287146383234053155765908836159120013959718075531104858350124214186822464718500426483763401049655638800363330182404281299396052241083781324583074918819175119306543997538698657969950396165836559675776780935346954634170570183498930592387715725550558262109457366146386082848298338759792573415207830600599249232926501903014879353577824062297898937092540840183464122859932661199620446139490127921516347475871642595535509219589782291536753505013167430255388325003501313430298869711926297837331999825278035885514990970955253276422659533083243164886592961999917626440846570139200606524188961932131699749071392011665890447885689742593248192758526909951999582519423903712673234984866789564077090889049102396081745473875726778065638564325101400778929405101710827056351064125775478818279737842771843210594674851606191816133615898476286510450670712328898370172911584154476403482298417262514231000398456472314867916584676024560585561913324267751234752366112584118631720609449797066216818356200227605698886511898433094003598751724654353491722343329758696930866784015005097164965284856)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [15603897595387830774328300731419751986562022028722897091473103281114108757356902662178,51628377713585477070003164393146467888259588374171614822285402,51628377713585477070003164393308846007332573134069583148499064,10304662521887736754154189502431353,6302292201365414681396870653460236804324456775549650747531,28383391799641272472288916127083071758767707755415861597223326147801268367,1904750941246642379116182650214764704534942140389038209503282253190715956480196809,3464721778521638733065960838829296882622826787769701494066691087548622,422939670229692228157465922708653917720297801318094054311024935189,15603719710692494369719766864243364437259756963076989339736748098694189004641704493389,12750435710783931305661686121770658150376385998252638517825908805148425026019498240461507079061845,1682747891552237890955867298371831327015668873658813774223667591722634185291712411782231966067,1904750941246642379116182478539330184255777871808228030958104813964731910694519157,232513542632646774794455868963053292591270163105015962697984771573905781211535,232513542632646774794455868963053292591270163104669332232396785614844024373677,422939670229692228157465922709986066531697037517447284695370056114,3464721778521638733065960838840205858325696722221019931265862294847926,3464767858876300299812658129758819740876538291933870637353402797146598,127825671869992913876744330151881641470034121293944573423171684067313071235883203593814527]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 281425539008710375246154501035352969987049396411713627982888173583422321974142612464245413800023333475426470557255541672581764056366063918219415683576042915119422277561455689807387464324297869864348386523666573288589020711811259644705624297519345892694075939914172737819587559699447563810407675274403217234054397897392471306289449490517553020023123303952637591991279773200406250371299692724872557422907525812844883266123609973343156249865746807002600730782341308626882086315352205870383806719886952706486418166163664098711195939570510200153871756525256987910405633241154756044404883819002387736878117772518869350580541914641814645661795084757784039518669282502530324669085333825161682469885987711846114551121373111280454926171053918765232260123371448119827890383590187257673858341634094655538225051085720709553689087937196620656682540893451121241945191260546926504203021889655939626047802994291243447636631443106508665340878168274622201454812245052039659864883932150539474709699650386232266357843958891079766873764431574260148408869024571839053925698959337194020309042190307597360918055347274696160963238721604707566185268271801654063608951323991107996157158527124344873168108031759525769061755232854999646507428238798614036751696526698016973944833149269670068768655883944774186149491631081700223214375693725434896536843650267654016621269151404675904361514005260907658739971560819561055150335780565058677724373873487926725903240175059892518084149164030523573320573560218115577639330215246785141162724689473891077396285718364812638187140276384211392216660723630846855816960692372942922388824684319199643516234877014756134109533306219946249331988271317686283527789667891303221649669818601906569122057417908390897521199876338226422381285277644748758790254814539816081117915477010757178386286749594687718000335081777300074164925385408885640518735470278999494279303044760327106410568288109425624303016204934188523001035912311501559540310881930476367023987562400909883522603680601569661562616609684314907421290439022595311789484498171266359028480982527472867477036749741142262997953409230254020572096799161088905682265328652485005894120173617399308939101981553930597689358835485259011903988249061926684954703168150402316601999750354757825279306847100071820689886478784585240086351487580854609060370239354962121340734428039931950264906210587912038540930351685697757624305524071610301399104855480837350873746062755813559850087699856027225729944153453273322330987791768073593905147407222116724580819889441733646686800358231897934113134295201396756307321584086758599434266291947806341043159820446143843364550010059301119888397046370124012061599712099335766194089779259673020162780675454792898470043862801909059706320017078327132446568950543163903549628945717293651411643306461627008209124575789352493408249428046680689803228)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [19125429634023609151354417371006374456354088571122069411946136729918153610689440432702,156675033894698349735627657237807513666726032303888984596122274861484555821774561484358214,28383000809649264501276351191778966376117336401334749449997004193506575066,51628377713585477070003164393308845994031437675294461810459461,51629064364378158745358260419351156665030586782322749059908504,51628377713585477070003164393308845994025829829058460994782106,154185807006744551562538216692378703795578666147269053861357468468136727598178117702730672,1157164260229858089914353895346678274305250295826554399728016029340593183063831913422383563697,280462349122434810055962255669107805798509043156946121387006346674975225758698,25742660369554921175646848708210066844156992085201456858202319801162049345050276611064,259291274193435395563526091834159249627194138816259922533139459526794117403869165492300222509164327388642315864110415732707312639]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 20563864982657028883202862148169323832565229558086297772542134762489247972082512226157447914698054594701963883802433527527130421692833994734603381683133703727751552942993667870919259020810165336321229353564422515004314226008756804266393339501918113791622870812045583549229117158223138853705803198589994621195331649932403886751376397383010674190762434519761497770988396624868783829500212162826233359657795642082423562613550892103288321434452089750341952114252872956651884123943304520068202489665274963869929149610066456888117201794930409226623470236910384161199245796293790934654958427544284842371079387089705546479676709547930988918487028985592033690012525976570800691798578462371902032653068263260177821655228902703606821330015448406928186650505173915841144200522551737938748871734770323916075134750005811630815837778697602979792519485386607020766129276359745737028843404962121635187775352388790860892633885992655108686840598811194698276647147151526444269267529501255544020322651843503772710305498563466557065695911468466628470536130099128460508163232513779923862235559818800247242962913329094258223242404661696835695153029110233300684792720479596521722634263512843326679364032398956158083315849902519237690686754766398355624104444979863368906386063845302521160406796886774470267225891333106729521265809545914063768761731632082758304027484737546338480286203352479676919909700280793271031910822350403198430769159383620674497483095100672008176141602552453965050825590288913048986551420613726036614709415612481742344011977821150699868498255894874069517146048493923631591835317684686905288092454915455033932555064325982596660928400428231683826528708249001462001918517198054522630487019833284722897968058356655375463692375520510769112688002594254358994690566546045640037102875729936360542452704529086409471117580095647635253082827956958073369837180607824155398118341874532489950401056590803899083573664715993123777402174286112422295507011125648398764575856716739664932394813629532062445299280741250040549977520181467769451801833334807306592617031476086669357751463773554145726161773211665185932830741479313024494832752442942225638395483466356252841418689481782952820279381596990613977097235381986229726379257420418474450733801307115245251909423014394364760076696763177767402016647287691814638558912868951935448480711498845256539328502378836124645584148904618986385256568395779032479050251241036759310337616539619871942417369855197237064978441817556992935862587160271546846029053783077777514279281047001039815808740846051333182819052042075719625083096256952534469699840902373459681025612769225526127584149285693788140521780715442631376082078774647982706065384516639585376032107166336635560855840746686492551624266541225177611225698314128150775942108707992)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6302292201365414681396870653460260987269148518530099201387,3464721778521638739053002786837094527338564836774664756143329748731246,51628377713585477070003164393146289611593090950527688853701999,6302292201365414681396870653460240431102095772218362709360,28383000847501493872556176233480715174222220162545561552168321191890929009,28383000809649264550322198829769451143374002906048062235796639263524930931,3464721781534819217525497239537784614994160624653122940755730423367028,422939670720135702584246345117359912339243071812097889219934176630,3050435381234500951667375228279,10421496534985798134933612197788371383132596281660163638693,51628377713587304125466685957508428052775533621520734937695654,372367600248345565317449127,297430878387744798961616296,3464762923367724752598219131614781045062241653926147028874647812982185,422944692671279144985492897090085329009279205384842610150034654634,3464721778521638733065960838829295553070282738639919214549304687248811,422939670229692228157465922708654404617044285616328563019696326060,10385831793732907764429124641899949,10385792179651207081740227404514734,10304662541236600490123030164850095,3464721782539155495188097001833052846636476400475163758518081852556720,41525058277018443173428098145247908853724097403877056501885475021489227185,2786653348949409573447606639118028135517142521878756336998428386754829418601006514,23192514651885887426480192695184296283344402886497769670371740702169071697477007328691,206902070066181935631008734995941663719567109409631250423667447781020968874707628456068532,34236126601859718024409455037732875541039149129292972575876688219581662647,51629039877385540726848634305739597614812944473762180787094968,51628941785698303896946942665605273845413402377436961644496313,51628941764742928045487123898671289792719157370855286860170682,51628377713587304125466685957995225690301293520585842855527867,6302379014197608959909667254993111721857934041987843114428,6302367041576195945152961330406962110067437020588451055037,422942684170396246533513812354546549075734280104406806797386794430,422942684268475961148930699289480758813354067856006110617137333695,51628377713587304125466685957914096051886834412842643526796737,310731128745075742011344322,6302292201365414681389559493835262758005591988060332410308,28383000809649264501276351191689589170751350388275314067013215021088130502,10142353746805225920159437116425672,1050904281231772643206916975981043654510026,51628377713585477070003164393146150901856497031074261710947787,51628377713585477070003164393146150901857087326884620416599500,51628377713585477070003164393146150901857087362926611575096781,51628377713585477070003164393146150892184795182121461815559630,51628377713585477070003164393146289611588368674116811755898319,51628377713585477070003164393146289611593386837023207095289296,51628377713585477070003164393146150942959679605935889837508049,51628377713585477070003164393146150942959679605935889837770194,51628377713585477070003164393146150940541827966706631488423379,51628377713585477070003164393146150940543303850358713323931092,51628377713585477070003164393146150942965878540635578207323605,51628377713585477070003164393146150897020498460579979588126166,42186938393362447507534293791076008862928577131765985250981997872319579607,38874100146902976889565610977183036645750908762572998583470663308694570456,510158041147287458545110449757171802834259705534384149747827787225,28383000809649264501276351191689605508293376905892870788299296426104243674,4179214673078578860401544804410751408331477682086033435049354326754779,28383000809649264501276351191689600060452355051776752118382032205841745372,28383000809649264501276351191689605506963662132231527798958014747662108125,628634369274414293580268230901301039193016694058107913074726159838,28383000809649264501276351191689605504304962593293754277237425936014296543,5149772753096001893009557347543458113069192757724905611756476218754528,232513542632646774794455868962321203689775856503243934144142069587683144418785,28383000809649264501276351191689600059787091927645297894238196118066578914,5149772753096001893009557347543458113069272005235840872184138299622883,34236126601859718024409455037732875535057623177972621311680246049955169764,34677838368054314106805279412918605168666792167154128842797367784242791909,38874100146902976889565610977183036645750908762575416435109892567043982822,1904750941246642379116182478539335666002069493388713893455921849655675770840827367,4233134566412880139990878834584790669029189977037308869217121867744744,4233134566412880139990878834584790670165529802628270785611283458278889,28383000809649264501276351191689523826564689426709659822224472664310957546,42186938393362447507534293791076008862928577131765983775368572765121824235,422939670229692228157465922708654404498173018770680017366997845484,42186938393362447507534293791076008862928577161476546193831124469898561005,1556451664237289687292726312882086421618492139756711605311693204158844718434513984059249739246,280462349122434810055962255669107716383192048830552892602855922464435179668975,388112807085252210488813405794372255737307062509032124380422558032465776362992,345595399318425169981720934738322077027550980517187642730984312820490277504497,34677838368054314106805279412918605160689639340399512258377229060906698226,3464721778521638733065960838829287576484947439783894021267636628604403,373638795930587686060867032668286267288324727543945097032199988341371621885428,34236126601859718024409455037732875537051465201360556063885083237954471413,232516745460888453826081367065315312371600467307301946136089438866271879841271,2297839181092961383601331029497,28383000809649264501276351191689523823243485686348925350540481394940986875,1822459324789465010257437967868,232516414473651201022820660589961774573673867356800705662638584823283713328637,46494315646707649100381122366087367179488895863839734821602492462624720382,304682365432403356508800511]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2036521041881715298651337801711558653454276841755429305464119275711174927181932435948143712125631735257514282138908340632932929909972953301007309910967957329320825857656779862416880160386216776878077413185380120729968343018216636274287345001227951662689882823318857101248247885301368710219822063343552439451440214658663291908617283112524634842175366809239918427295018623138366560608864657259411528022574762087685658721410141593893278057718936766576420779112943462742345868774686783472435475291508775047988703128502005576765249131896575226692681837445578418124570602572147060652677010083142226876626902448761686304403383464561026346054195201038451392715296877405982565996446485502408676384225582087979539640789214322834303191974426161264659298334793496096889632260269707681863477245824413861204313123817563055125784500509325574771119843741229558903025540982378548993637112113191086009371368701169160661182922436786490221187416558206270719176266790100763721640848379290100819508623176497939348112499920567845941207681144127773919521656625625224669764354884163851819609065469836204439648532806817407064439367084877694940952601777130992456574042416808369804997748245096196836586049598723080956567215913976737353467886629664799237814020332872522748875821937032024759825158208250116088658958905122466332214333933551324685242803925383277041342201491382511115689216889331013305518735094778362223240038425232179221865504701659320984326620673037542443581083657494976230575296033008074415180134198687440412992696036786121031843965195301247243958886142651921595938147045299915639582965052460919837175515200719234291441835137447264480015900740651149005208754477044944689086789467457198893693084512569628570427086160983157061152408017980125390226114897214873244310287333680490437299588686696932665581486658927072933066950567689016158480777761651937260046100386062110561175483387304365551773051872922411551150968657596255918405313739602179331462917622143456500807948416376603338620884579626183933280066859172692127555978933714907283417793597166120222067313832524695667724452733874410395826885144961532643859230114710248743396199687965328908617014507034527822145054912836547307500862511673302711800839196379608002565189400114945415172864439500837486906934317936243972167378895474372381785386271301740571890403707033589827018939174554847173219421770602704852766899864192400964865297615038780511963313444237926784225442179002057624492228771638477854675658697436345994843016761196553951495863765176937064370470921127858700173201184394396109113619412658323318366737978649228498950859537976561840855977049810694302383662062473019285541628786833690966023846058213203618451177445159819126701723823739434983591025276928775402322269945193224506117451873459161374370255007883993738241647078497255439899391107256179078188482610302860544526753498765419732197268521436842224052170338651518305650637052783075026904319993495852406711607306522689795893104994567752862930283053752681822357150801362356591493351970435717199966188491502103644344245917564206390425113441024102868020592280877968570279678804490021082485177492026264845619420192860211198091255099765892643848294856751622502479452513635588)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [5675491713105439369005564141740340911286325959884528372911645091743232,11062264088866949765927839556361953902599521795,422940474458853099471148243469047489613274415527734178141430892046,631635856185367139739608831080036301161999,34236126601859718024409455037732875557655635456092450239007442191965767195,324015290136406672600614429,28383000809649264501276351191689523811941315352727047207384273433825265182,28383000809649264501276351191689523826566312356242378652840275626436085279,422941077183312130235529826924987103044321864025613372094676223541,318456628403429186679321485125083436201991444582998004399776314670936404903479,1499386304254051752407452770999453805729755784723807282564324620489898806517446883396314285629,3050387024349236269293706069660,28383000809649264501276351191689600054467907878829187978609591436792415974,769322778486989096850203937189969722732077430204549016,127825671869992913876744330151479195875049908993687207991209137134037228715885466186172344,25256600349875724564332120971184285119459440088045946801063443996228987991745129236411,47377051646148951475685230199508331999182991028930957832286103557956192218,97344005938914347563302494714787464894153292774424137199010163941334784863957898100810533966954711009,8578235629231980138318148014906716753803626458564592480454204035859920960046612674301722553501675,232516635032900829643286899910306309852551161837929782996332232833315091269615,15603764207425483276813407260118285222991838645711546179943990542916108071979588012026,369432441029981548073151089890366970400969630068929327156309614526231095472457484057672613230414850387489102439565311]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 50586219186804463053658175622332718238238618866583864920640592980196474279405933428897605630724635230201153091887952048722465257358126670044296540960370899159121219865742808605280403764458618171378362861026040015154091573158472756011385918788323966708518003974143275181997797908445214044997667072122924347401630064159257195895991081274618123824516685280349965839825916648110431498705387378801873434392126792521325714067903565653521189125196347217698084240336989375023481663122509807880815739704185831082937413722682407332397678500885381167289021555512886103608392711117664946834094934510999941729560391030364857141381383938382252472490651527570314144452038184791904770756014659086613465256236150099747872002882962782838959894463876992669879415200460704343405626394547467712764348065760280976492508675778488969504581057389221751257541589814430841916814677286316868310966508125761831919137934466987330303151294153852139808204124919789774459260201489895029301209983203018105865237837804983550868676479503135180669353493323440648907417612751312304806823331754036031700954319887065541901682596891963251082354958064909357549431540812260413744568939449215846633215228617194240187696204401335615124782753914115790955264380608533518943805231343617176815309715029030554127505704039379627105221673765886104879225059182668131512499060651787521871886314957201723374934140026213944041699699207825966582804548492189003636840121117282297175438130890715474308317705413799146212585060640986621661921717965293278910378198636242155619979687569899588240441301150698561388635855456019317208045313403748658488130858091110268573729694160156003252659729801476287127750363056508317409744769108210092253951782904675370037179043071829062604229878819821895072271793322452466409557676092406135429442217608918926733002449553976296661758975408558813799976285009257693001733959725909514705954084190679112678713353322848826349487134763495213192239994621793204769690803900646660212239252344788732830757209738357044355041811715170183111775883831769395896442296836375917498218660976651556505694942993220964874729382457577085825760931333051075574483555381430500011559651983864766090077274731840532913139354892769204586971155379104916729225843945308263210847452519832823308051600619262067330895834537670502870557085694343599519202247849939694804616557512362918484817718855726736406194245346707995457974907275293073606392526867286857919569578152911050962986618738318664548258506460997365235498855284535899722979599334613985812711436588387448873705390921387648659855454252888060086853561357552982999897155364020349429815835535842542350730092519620428908663318686572537576532099517065815983325479918746072701788843575584784705932261159791962800640065323997088664357435988705500539423735511901881338021250338499529664019552609206658939724957396021049354705287867583814080938419077272890798720852794671217748322532569578412026)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [422939670229692228157465955383739999115418954191632799515278592206,4192694646412154180298878311954261224236283016644796886450946528037226,769322778486989096850203937189970608175792968263027151,769322778486989096850203937189970460601840378586614230,1047159841598668153176078429732338532588771893303504108511123717878930923180593568387131787742,70272906352079229899330874388547192857048494381710503402914955308744417904496837432275153927416334847]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 23188854977900810032524161235790202940114663596302369565681989619346211892226089050684962389640266609172132176525487026126377643968457063569680079307864711448015442356687473624094892307422855687549061985344481124980951769486414030200838772950475150707462432759339857315905233274675629886774972830937741352289563657457763968303238637696747890023209585774291924061084620985249053840347183923311822876757434486090071229202454496963371977820360387826478308621000191831577529607047587841555416068440005899704811091614443809981284136098638424615608374754032942388040591467894132789750439456738004209062351080937323532633427781320914667695516902967262688301023547388940653589211035610573762624567723542909162161564093179904316080931909449446351796797877253270980573503662647551964518946800141368282843113056626138840608954715901732378641737394608163711694982332249710171314327825856527363222725597517073465181255667950942595655863440289935792498744086341877193969124822828855485722720204598993340781286325287964503245300801862610302537285087215954503869164423533766392777698743172169563406367579349540655777151922136746933538907784519223172957423131695543822074601995684533002638226126706558120424287701183242199210357038877826664535198199111423626120893928266850308616595062135607517027874373276215753033521168694134516224726992034620112674413009723899949039304796938843950919745877946784933337050187449047009616642348970076831226206014417185104496401282229664998014226334389133142087556647890178776137065823042196263296000147673575670719280096989573193369223071997686383113946161489478470487920299711322062302801415300907064838788622908010960961783548241382359663064502262450329212710875021016339942939829423847428502274979314842998344275232352821894593332674521504180621243282186147863722249019106237438915731071692815345552717432222916471893854760952034218825860987465505809062815316383873364666308620613768811522168994215908196941377489975747873667115729049952778625851040710335540982669199985660725960136709806550147305565742341429200096761605027693417004948420113440555492204900600372183819512846807045589029422417207834684071960417747196855289202284222958837927333404920360689984390750593644245346425014291616424367865510875130855475517351404494029144972627324662609337292819251147791124333732291146116619121147179425951689108869195828451698772602553563456722975536384337024796504964416086328252479608238343715910829995493058093273049696198487164220707295929461513554681762216347819185294592066808773873519468470561276611928712331848593689586575720349669914089320886657790559179454280381734383078220132490111675378183742096111958640950628071803860987269477408801491919271057166298846398650518846729242950837585062944740104164726556737228550097025209208305)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93911471983275036236597160301509849686709936343723]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 172 s29 18944 (Replay.Compact.unpack 172 18944 442343474134052687401073804620166681264253258574666025823702142872737739237276392577520580648790262799660618784779363054961055891738673287282169875780572693038784000345430977045622413177498465279688333267050974562906339073864322922253878156651953907586237313502264405368297474814979173707669226819220924787892422254200969892711780234633790425519433014881033474265475096954520327791973118127080970508329197390713865102802903792438691061445644105606622985588302548723214960010926708535992141440561478540761476186913339678125640480555065456599498676625114837327852448636577418389887893952580592638983268209593720965216718685868958324295741629719269647566779930901314392437456519003046730228001656115481738943927445928850050699609398165322534253413905331238730420391937431002142852333863512986664630239327892784165860153718475833625954900079157904125256464513108371789642803163134991113754287701675906275980645536823490982870493695944)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526952556223607464670546572165862788691811851931058857574400 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19115
  rw [show get s30 19115 = 231584178501592337526952556223607464670546572165862788691811851931058857574400 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have bit10 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337526952556223607464670546572165862788691811851931058857574400 : Nat).testBit i → i=40 ∨ i=45 ∨ i=53 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=186 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526952556223607464670546572165862788691811851931058857574400 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526952556223607464670546572165862788691811851931058857574400 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526952556223607464670546572165862788691811851931058857574400 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=186 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
