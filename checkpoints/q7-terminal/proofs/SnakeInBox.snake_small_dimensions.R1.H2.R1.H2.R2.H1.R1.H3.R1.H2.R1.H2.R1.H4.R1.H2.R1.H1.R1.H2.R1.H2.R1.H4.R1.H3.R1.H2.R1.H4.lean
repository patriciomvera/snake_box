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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 79791760605869319544422404)) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 42334217707533))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 95118293049477))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (leaf 1171471)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (leaf 83023128322179)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 117108525670547) (leaf 86321931657349)))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117108525670533) (leaf 7822230218758660702340))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47832447000599))))) (.fork (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 87421443301523) (leaf 118208171548823))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 119307280507029)) (.fork (leaf 119307280507017) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 102815008776339)))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 1286173)) (.fork (leaf 121506840682651) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730837) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (.fork (leaf 86441664369572064459407374) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528744465) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 94019452690563) (leaf 98417767637123))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083)))) (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 95119098552483) (leaf 125905424130211)) (.fork (leaf 95119098552453) (leaf 125905692598437))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)))) (.fork (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 8486322024707295297670) (leaf 101716168335525))) (.fork (.fork (leaf 101716168319113) (leaf 128105521160357)) (.fork (leaf 128104984289417) (leaf 128105521160329))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907)))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 59926403964941)) (.fork (leaf 33538393350181) (leaf 59926672416805))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292621) (leaf 130304007577771))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130303739125901) (leaf 6936768500368374268044))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 26941189365777))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 62125695688721) (leaf 62125695672337))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 106114751783057)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 1466419))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 31339638464533)))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 1515577) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 66524279136281)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 136901614182553) (leaf 103916399648923)) (.fork (leaf 103916399583387) (leaf 105015911276699))))) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 139101174472891) (leaf 103916399599773))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 106115557073053) (leaf 139101174472861))) (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 141300197744829))) (.fork (.fork (leaf 141300197744825) (leaf 106115691323553)) (.fork (leaf 141300197744817) (leaf 141300197744801)))) (.fork (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 141300197695665) (leaf 141300197695649))) (.fork (.fork (leaf 141300197630113) (leaf 7121298999747529801888)) (.fork (leaf 1613893) (leaf 55531042054213))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55530505150469) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 125907571875973)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 48933166964805))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933703852103) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 1695823)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 46734814781461))) (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303)))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 9150593986187843141784))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245001371)))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725987057693))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 105784551419033653416149022) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))) (.fork (.fork (.fork (leaf 53332690018385) (leaf 53332690018337)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 63228831637603))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 1876069)) (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (.fork (leaf 134706081112293) (leaf 130307766132933)) (.fork (leaf 130307766132901) (leaf 130307497435301))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 57731273252903) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66528037642313) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 59930564976683) (leaf 131407546245323))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109)))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))))) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438291503) (leaf 110621361574202983892762670)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))) (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856716849) (leaf 62129722499121))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419347177)))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419314385)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))))) (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (leaf 141304224719069)))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 141304359002305))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 9482770506747171700960) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3326217)))) (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3375377) (leaf 3408145))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3522833))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277077) (leaf 3326229)) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3440927) (leaf 3473695)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3359011) (leaf 3211559))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))))) (.fork (.fork (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3440943) (leaf 3457327))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3490121) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3359063))))) (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3178845)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3539303) (leaf 3244399)) (.fork (leaf 3375473) (leaf 3408241))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (leaf 1105931))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))))) (.fork (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543)))) (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 647179)) (.fork (leaf 1695755) (leaf 1695883)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 95668115193886))) (.fork (.fork (leaf 100066161770526) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))))) (.fork (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 100067235512366)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12214460470) (leaf 13893025846))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15302516836) (leaf 16643981391))) (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 27, 63] (by decide)),(m.upC 31 1 [30, 23, 15] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 23, 63] (by decide)),(m.upC 31 1 [27, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 57] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 9 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 50 5 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,81369497767952,151738241945617,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,332092513292318,340888606314527,464033908625440,340889143185441,464034445496354,464035519238179,85771840229412,367281180872741,376077273894950,393669459939367,376077810765864,393671070552105,499224186818602,19596021803,23354118188,27649085485,55572729903,57720213552,62015180849,53959954482,57720410163,62015377460,62015639605,57718050870,62013018167,178140481753145,195732667797562,195734815412283,230921334984764,230917037920317,459649822396478,477242008440895,477244156055618,512428528144451,459649820430404,512430675628101,477242006474822,398961164933269543421546568,55572861001,58794086474,63089053771,55033827404,63089119309,63089512526,63086891087,34536232497912903700561,204530908565586,239718501879891,459650896138324,486040249208917,521224621297750,459650894303319,486039175204952,521223547293785,450852653797466,521227842523227,486039173369948,521223545458781,21745864799,25503961185,29798928483,21206896741,59867893863,64162861161,55570829419,32174977212080062009452,208931102888045,195736424386670,208930563919983,477245766996080,490440443531377,543217001664626,477245765030003,472846644777076,543218612277365,490439904563318,543216462696567,490441517404280,486042931925113,490440978436218,230925091967099,244119231500412,512434432610429,525628574109822,543222907768959,525628572143744,239722258862209,525630184984706,521231599505539,525629646016644,516831405510789,552017925083270,31947657351,33021399176,31410196617,31409672330,31408623755,33021464716,31947067533,31946543246,31945494671,33020809360,33020285073,33019236498,26576785555,22281818260,66311590037,67385331862,65774129303,65773605016,65772556441,67385397402,66311000219,66310475932,66309427357,67384742046,67384217759,67383169184,60941766817,60940718242,56645750947,302267762492004626020765860,274910391472293,266113224183974,266113223659687,266113222611112,274909317206185,274909316681898,274909315633323,257312835670188,257312834621613,257308539654318,556419732115631,547622564827312,547622564303025,556418657849522,556418657325235,538822176313524,279308438048949,266113761120438,266113760596151,266113759547576,279307900653753,279307900129466,279307899080891,261711418069180,261707123101885,547623101763774,547623101239487,560817241297088,279309511921858,274910928015555,274910927491268,279308974526661,279308974002374,556420268658887,556420268134600,556420267086025,560818314645706,560818313597131,552017925607628,552013630640333,2317670402008590994683928187088,3723878398533908715133967536338,275657520292919820109484243,33945864616760112255190,33946116849130403926233,374793864665728548109258973,295012731564574974149791967,2525699939344351588941450088673,2476109802223759500190707257570,3367337155829698736959615799523,251482546378130106297258213,30506011840789485172599468301488358,311907879299243541086212328,23909610725211147210985,2416152811,4026765549,6174249198,10469216495,36780085489,38390698227,40538181877,44833149175,3490025721,4026896635,7248122109,11543089407,37853958401,38390829315,41612054789,45907022087,120960507810056,116561923903753,116561923379466,120959970414859,120959969890572,411265404080397,411265403556110,391704363136410020340699407,31289353326164871090448,33650536567599693697297,394124871286943072905269522,33945864629959086248211,191337842970900,186939257491733,472847183614230,481643276636439,468448598135064,472846644646169,481642737668378,226526510551323,235322603573532,222127925072157,508035851194654,516831944216863,503637265715488,2525699939344351588937154597154,101210296612,37635807919851809476902,116241502505,111947714858,110876397871,20203726429766389912307142815322430,295012141304800008190693695,114094936384,473913975381508598435877187,494455678061052546466844997,3723878398829110705291095970118,22068380863841420033864592079065415,295012731600610359648588105,2139382855178826834701491671370,113021456715,82956423500,2981099858849717077200128315725,1911609144309427916660282003791,102822875487,696982703006230876627884922821027457634659,1911609144309409902263651832166,1911609144309572047243131523431,1911606725867492890238977347944,1911606725867474862646328332649,2337464144601039569515252421050,2416744296976998214624686019013,696978715322273208257674721511243397075400,51629088899283917207837890268529681553551399180597134475301328,36750364204313750999506,461828554846805749273661908,85080409585223917500413821525277938133,278084965896596592349352407,3268312835528038054057002471897,2198811229291259196762999067099,102823137757,111410909662,110339461599,116242747872,2416750342639168027681126224353,102286266850,113023685091,110874038756,101210362341,229719520423821944277668326,3070389910370320142057245184487,30551231273664879989226,113021522411,83493360108,478750269027835068952154605,484784271504135513069195759,3723878398533872666537954611696,102285480434,3819501137640591860,3070237586602510439716137669109,101211738615,466650384209916075448603128,113022505465,3783299521305122794240196153850,3783298312084155274431668621820,2466236504464184582819367490046,466661010831688777205092863]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1166083477689988409753862149700444228762413051359735821538263745511982781928753227745682417924622607394390617567740846175381267468922201247923372883935921874406577037605746670737918476684146566683894919807058197756572443058538666121636769880216380147044240439278152185543293696945388280999447402989223788985104187599489615799651085841401563397511090010390701382521545935254843172866372950440530546028365917281688410648691887924566421394630696855077647952628371610333126550316597667541436168781267579003932414788383739349520639095888084771173425781275283456876246360772324036457320260836907150345490753277492957307627645960274104024389305128012964292732951927199257471129199451036159244935543267949197782055045012775791940022671675859928982579793647948528722628888414756229988191014216327831830132838701632950533694865351975439123604473407499887206105844430474284430132347988264703048438349512680062863227587322690276045211929223275097562676868732142907463492539848472267011566732636581436056537062347110181002395036986850363757490848634028132579226577357262322022201203999264713729472440914867805971792196732983207251760655596168308076544008942109367869362529688871275722043396155060213596529515435570591874494858421943512640079937457039354708420204579390880953796968825273551164285721415860254237682312062018726683027518365441129735996756835425478602370372158035531055179832690587883354908951410598807076373118578933539631101481017811473147439546104109947062821116666001530903122382455012813027043560799694410250638482106145467305320030195397936255967175876581243171285476174296280709616052147493638918665590766621038937209213392331852588895925875093621828519862343630844982458542031179615211722259610236889940977384870523917794850883857360776215664869221601753361637241259117074776491724183857141664672512601669457362892198266431601402731680942838964745378040179157948628226088709333599915889085999612110313484221219085474896689583383254895498786170526379431180409016729961535451853735058544333722283247883805085408974005547476142936691940711086537463411693573596130263009094825284501041903395629607974793053077961763166261534785643398845759961733887486828695264973018086379818438350457046454246977765771599637814471595019817644308322402116162585899111242454934322472087752054963329624943715201524693157365824009573584693297810749310998552490153682124797675597049552206432730091199099158821971434535802891442473597219907139936406065626770640952999666213923090053040450192546148021992241032704594205869147792230602976229255545475257329573458875553949826498816002817502997329989225514033577214612640293050235397369469874337091511194758563266523330179807914039853079124090127313039174823501411529710948174403555631522245005958478815681895124102407330231301315641628942830415056212148868612007780957568297123290037536277877899024438799335855192677323234652800991548480519446612136387569006254894817720865140628027838409910134671277325787438241170094981704689759268939219783201715248993835812026625185696324584778967400178422790601560413038285858102361424425407519772498133193687456651999378160113642565587941058632677729176066743279898353537413716349924540251659087213098704057657096262731488731237338838941506597651981717817766772205330061579899467169906481535887289630610394183658886661313409522215454585024259495668149544468299651569531110677784582427196123394302600734642970545884951951194547595412010302842282000834163482052194445836989653426882686044268227863321010637133692643756493189639974447557148162455866803038504215550854545484137566532450378655402808874204757056962986278582705303577478343707759825319036240732771304091357491616792121089428490756087848749342153612310612363128068560213942573285814779602412766240551004148024640998539218518398364837229628714731948034565025874104938182519083054708517253843582344214078536039544514810029657705316442776796582672197983630085124847139041422572160971650194779185893653795273293589637620170042483186969622687653281030603445278227660836320348401162889378930786497824965147250302743168566288723694774152429444268034)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [470287788290532664729211392,470277161668759962972721666,67797605706495997883648211980384342534,3070244840157428127491185906183,102283776520,680645826161727554313344698854611398824458,229719520423821929511358987,3723877189608053071708579172877,102823268878,461828407236833154376339983,3763492480381354750471275680272,111948763665,94768894482,301056475002715806500065812,3773395998924588214412358717975,111950074392,102284038681,3783299521305122734857978090010,9817300338970708342938067867996704,114095002145,284125610047548079492993575,295012731672674566863458856,270832000265732524266361386,1733320387077744279796490441260,297430878405763610013012525,3050428136091370625695795515950,24339961177118580650671964993720879,1822452069906183584195434549808,3763492480381408740881655829041,302266581756288516842918450,3733781915305984538622387294771,555392668548685884668290331002590109766197,16815420743458435572145318164672261282710884925,75729922594317519256485578309858745209281148339661022053995081,101212262988,3654553756333927461526159757901,5397422868257550026249611619783533401472406097,3070237586602492414317411734100,29856974740725743986936139547644502,2060145021258005580073207796311,2060165574030118826483498029656,251485055297462513474933337,3723878398533908730519077163611,2357267558304590876233798455901,308312391481982579375968862,301058836456188620449813088,24989077542822864908519858592584289,70456386216624323759461067773664432741,372358007887384040822149735,115170382440,461828554846790351815905898,3783298311641415349487571767916,30992789678531565876414272769593965,116242420334,1938453072505124126963317885601132298506864,30506011840789780536677421177148018,479948568225676996370371188,479958604479581744309408378,400169500385016218778800763,70457359891139638563532955323616924286,110873776767,115168023168,30830520495764186410572067213316738,116242682501,303476392731346522186846854,85080734143412216007620653001469497992,3773381483992360453135567295128,30551285371840016159385,30506011840789780536677421982454429,30830530399284500837764636974944927,24502240263406274219370601326875298,3773395996563116707417011786404,3783299521304960605267365434022,114097164967,3733780710070000138491606799016,233350430241601706659713709,1911609144309409902262846526126,195868859424670205243167434,3723877189608053071699988222667,101209379532,1911609144309427916661356008154,261155133526676654000935645,276870283918130469516972799,3723878398533908688737902826241,3070244839271966393151471260420,3763492480676610742045980365583,250275686990192692815467285,22068380834827200363113491885986584,3783299521305122734856098255642,28558900509164714133691705498047260,3783299521305122776637540635423,3783299521305122741453168022312,115169989451,3773381488715303467134850044749,3080135061402197639036995769166,93911472059502939130540622436523151973003084337999,5709671416650001142840271284790201343992959826,28558900509164714133691707108660051,3733773447659456241663342318420,30506011840789780536692826153063395,30506011840789780536677421714019301,3060318349957280364977865233391,93911472059502939130560445194958800910612142920692,93911472059502939130540632109701136753067883402229,93911472059502939130540622436523620347364330869750,46204716656834136905936817857220107183569730120198336744821759]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6902078426207030812880527101244099765390474953260881765975153932223600855710787557261505871569988767261045963259351723962327918617352896342352344391767205018106885071737518292709103838138285907797737036499339984831487653242921545638089484292408999159677801205356079305857901511540952725181536650087944791248975677544422002218967818887990915877869993059716105874323566618093648365686032534504843879213289372119652341666987507040402122814216464348161847629903966092992121424537039772495588277073343448687207652302853044773823467342846318487760535693587262185806295997329543757096563329662021973986877913043427367314534480355721544103888275133203940370383636916591428422267706359161330387992911714540370006091310081063946938128278953937395680394579508096291127853817764014205922128832814893291012314039207430680817116779549251213761227750758612553832740824686996544730114971723133694636905749701701336206081799856985972118234405591711810975104653160018669888118022965846836467158902820602701398019675633892465963216555106080247783142308814884348532790711780530384936802177170022078072762606413270976383140519793721861807692307835269660707766848582490679172053561429856567238312283926043899062976234311880788934517083059416309651848328232248006626941597615566884741548884468159573396566907606538709373826323469229142579266226291906350415651533400028330658970997011210131955665995506805263083204856472975330174163850001611924961503384008477449601667302938184512795637775026036564011983990655382739880946967865073417030351086017439190979593748096171268743462119319139159655854322833966116986249912321588141452639327631144710399926705608301593470288584992370016429137548611494619437156216470024376724048243800112952704978072761121675465527045676985552689955416726543189012774638875290931124032395110689824464922267242809001008721111381121995335095779296297574867695890773630288491455165213000175932764278623166299952232767286179980387378273670363301122984076827375706224829583236347499933243689230044431133048714209713894303735366956741441250361155799190465912703739610970287929150570847374709591160884844183053437147335617623884895902670084644911506894217389694162450171900034140647877099058776648327156980103837906791756746904284813487164981648982130035683234860594247203615978719270314336792222531668264382024832617569163693043789368772509048582278524519763035915910058608896346728139544762779328611682837471221441709875228336531400358640187489222234622648971729770707695927240869905008753251935867127503379002645394156093707617542422719637033057795366691330061328836721449223499149346838146492447083887377409559236738753140858709058492628363086288414943487725849266755701057469091609331655811911303400952339714468450262352736214237550035818285123673721232120898586332757612477773325282795882813780429973178726680673495822536379830069287636914058074215131686618485537232284249934688194365300156307409559836019141984134301008947721784846794059898605967740015095975339689096344482012203472652428680904584046550614897293228198337665901180141340169416833434939093915999954462699441070262081458621870631412061717480616670247636164319936986928126617864319381940281940503048069268845368642511876648539088158061407259091432394981644)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [302259497341767517109326908,301058541308290038167606334,22717170333585490824875045145941056,111947453505,374776154674522877107835972,3723878398533818651929728488523,114094019660,302259202175810550217937998,28558900526089675536221329599468623,461828554846790343225611344,372366714822651027402134609,3000909317625070300434263118930,116241765459,30506011840787714231125196656088148,2268163677375189243215510410326,571731539559820266956078559138598772413527,305895129976429694563030105,34831632655246777521243,3050424501049698372594478257245,696981373615926283982748220930853237167199,111949288544,2416744296976998214634350711905,454574557099129818909021284,285340734711801393967174758,680645824944624516937202231289189549872242,10385851611652834860714722671236217,3723878399124258614864468776061,3783299521305122770042350179454,32470161148251430589568,454574999821002989960434818,37192743583977506772101,275668146031837441188992135,3783299521304906568672933287048,3793203040733890052314860622985,116241962122,101209576587,3763492480381300689685440238732,114096772237,23909826915584906826895,4576057476125529235,29856974733472189105270564448539796,127895220419994674564521869248765150071068923040917,30507002266568192810809319411684503,33649779844097590301849,36601258895891119215771,26861378024972473799837,23909718829193849738399,2476109802223759500190170059936,166172485690399667443894345174160053412,34684040540910610683046,3464771153100419061204723150404930954912466182456679226582232403973289,33059484033738884519083,20122527447360128641001240997893295,28383405307591196923298989593110315423825091457430858139839447432177292467,2476113429001218344082526770356,23909772878986988360885,32321614270791040505015,256314707179050564649096376,37191554706249824998586,34240472037204135482556,102822352062,270826244341085788651361471,3773395996563116707419159270594,3763492480676610709047746139331,37486702611429177889989,459410703171527897864082631,680637185043761743939122031412482794525896,304684728561435151883965641,253900722036519262069841353059519665356,33060384698677232178382,30507259758095331026126583596061903,1911606726310358863196350616785,304684728561435138729612498,374785156793719442012574932,51628990822562457322610605434026300758649586094050694214882517,6302382007354300410764567276121619114960158310301997372631,51629113452142761515822965255412110695216663336483784739951832,51629113452142761515790277544666938578767531302858137252828377,51629113452142761337384315956421953446481785121671245204985050,51628770170146625147979690881558970633780811546077956314404059,6302367049981213082238523521016187143833309344825907516636,6302310171625420832587507987097957985344368162927063504094,6302340103178730383810011760084589331867484571305732642015,6302382007354300432556596139844786200152097014463814079713,51628524925956544166604238769291326259497080575354161381938402,51628990822562457322719499779530765374050303899063484220347620,3763492480381408751883483223270,33945288098829181195495,34535439789602838222056,31584104809011551474921,29517529023204852634858,30108185121534821668075,31584104822205691008236,442485446296811935570007277,319167042423477278177629422,355439244338615427194229999,422944693235285405837634045442348933918248125352358311393129567473,285340291935918021595534578,308303831273901293110203635,233350725623694065024931060,308303831273901288814712053,282918750245189330402219254,454574999821002981101966583,253902021276796855387788536,374785746963422407639733497,1198400920284492276967687263482,3763491271455336935668464653563,3723878398533908715125376587004,3763492480381408787059264886013,3723878398533872686328894493950,3723878398533908730530352502015,35049271596843900279592537636476160,67796956609947007405797159546214552833,696981374102595161235098419262847787504898,454574852247050402700891396,493256788495342665231176965,493257378863210619048629510,4278463445251997265129083442439,4090272371908672979719595070729,4090296556919147956344774661387,4090301392622498481251604567309,115167761678,115168220431,4248735956100614165207198209297,113023030546,475112864947218479671547156,475123491568991181428036886,109798790423,109798987032,109799183641,6302322144247012275083873639609301544537399549220368061722,6302322144247012275083873639609301544537255434032292205851,6302322144247012275083873639609301544537003232453159458076,6302322144247012275083873639609301545422879293555445503261,6302322144247012275083873639609301544536642812539425887518,6302322144247012275083873639609301544537147347641235313951,6302322144247012275083873639609301544537183376438254277920,6302322144247012275083873639609303964159962238351853393185,6302322144247012275083873639609301544536642812539425756450,6302322144247012275083873639609301544537039261250178422051,51628623005671524914358909716837217994083566183292647113135397,51629113434178348051395414889442154692729494352926018614236454,6302322144247012275083873639609301544536642907099574474024,51629064394321040342951947422337285882835618517245311720002857,30255578934535570724138,34682797512225863111979,4863988760683451694,4863953572553266481,769322778486994541367587894376111883232045950494479668,769322778486994541367182137244104548429104519377753399,769322778486994541367587894374901038951047655526405434,37339633152164432024892,2505892906980683546669371757885,295012731564541987458782526,1733320387077744306186111587648,3723878398533530386369204688196,3070237586602510439716138194245,2505892906980809614469024879942,51628377770457986632706928847848577054476835266776351026615624,3819512132756706636,2416735833167861145145346495821,34240472021809630516559,20609384528984006143328777096271186,6302322144246387794324630114311864300875838892099872658771,20447046011897116604632826269275477,34240327906621554660695,28383135660396857411772466591973993919484014629197954891349464588879402328,51628377776446855234715809893188858479859665388614313175323993,85080734133505068915752721102109676892,37192960029468036306270,249913038346299138246847887147439756641,167502525477800362327216208234809529700,3464738239794979691823871255800914243336922398835188613355764245239142,295011698492852656843920744,460619628919076135833965929,302267467019820483630142827,302267467019816075650635117,2179007819572222628763344967022,4169536812676645629494037222767,3464738239794538258273006175805302671681930962037437780728885317899633,1377629194593401295419422526826369738511733,2416739461273719753907621893496,696978715322273227600782983254887592301946,27156778182317086840188,20852813059522141571217234651485565,268409573888093161519682943,30507259808878185001849201125791106,6302292211961613789702615469987787214039808240376310306183,2476164203885642158507327034760,2525624985795799388758018594187,162184639830051325739460439622682809740,222468326869541567297983886,2476109802223759500195002422671,308312391481982578569745808,32764300128355721909650,28383270479881471284303934096607874719760080864995679118089557863128536467,3723878398533314149815147074964,3070273862641348312204681221525,2476167837747515523384649094550,3733781919438559667073521161623,2416744296976998106865030305176,162184964348604980624268238839980660121,264782796933714012697236891,34978161647371867461020,2416739461273719729718365951389,3464772800011169785757754739175929679478627433810489845801738317501856,2238410805652363463629657445793,411048357058066173695497636,3763492480381300689674970961317,277154422952952319775224271699651990952,250569863037254002317148130494045099433,277153449070441320806481346283101099440,85080409565402373451361176314947868092,253227345304788505297110627480798631359,28485214011174031922625,85080896402689045958799755536240186819,6302292201365459282882615416731216089500973058022402594244,295009337021325854985065925,85080896402689043596913945956034844104,2416745504574418062178744145353,29856974723800044570495395517994442,24989077562165678022353925388539339,2971262836539134603908104984012,299846662153940440689710541,6302292212328238187775752989682009675479269301446549870030,36601709328421623698896,37192005138780329481682,277153449228916991009307096971806905815,34535493832798366832088,146231631894184049878747856996625683931,658865095573719212305854200108931993081311,305890702469599640033039840,95841588705,3060328028448395935792596391394,2337458098201018016701543388643,307100218566825491315856869,27599608148458812937703,19148892559436573398894741836928488,317309547632615659758158690172641915485339541842367981,696981374021624002115110838920198847862264,4040787420632753455921579234810,1125473186273193690495435806302118689965776031868655102,51628623005672254817656693508440224684594380130750886709728767]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5405169832152533440464903880349987369213362904313049969133892596620204471395135074064479562280443484722789148283833056010043399311398570495816237698064806252825982648615176897827296043207447632077097760125493530027853700902592490580412325181851497648296926296400831315116687498789904203282005204671682757480776094669348273380424261074735593504954966193782427304148887207708569379831218774429466179639123690028207784768658578034570186855028407719956640635751349091098319115836670019661957724286514959469815780160209489779738091217121515616215730746155010555671487202676449631451696004623827799458732630354027716112206490903475148905226047297005794023021685985706448545292294452700438295249332099705883505502572374172861731125822494421967995794904459006895697485586789789714712946054723397970893169883439615015778105032442723561140943882060087201381627649907534254116559944628472834086809370913352372502199027897351465992173133252279017031819211207029875756345539286110105997794588527809316767954451225727170030554385531521029296313598611990905721483184474237470468616984932436252404458668110132039877014869223212921220204109641230481174798545846328403675934253639115055433273591629835111978390269537416923203912480396781802599445633792130145948710975545966004759132750709515151313224095286333813495085942580035951086221001400505542385397799512973505999196493767473143624906616474412280897960285121435763572384897332585122159564245777463203625296170028348515055734211837322507817276210583179508796366634770262116921296574505912118914042456995125109264664380235083272959359379382197194757072780073218576088285335451201718221829087027687400461529171012141513108917871407444876864786960933949131821094951995247780362510541301136212829817782034905892960369051621882527786299737462575763122243670382013721186799667096600116179170415934582316424985186688861362479195607277217248035137511363872232332058505431019808973948609902698367375463119139436094918631648535712480298241863417000011642830146494095235373471275702739867088733202305252913560148746463017809865133237391490748607242323867746785368305106962381397900531218392271870945528709829569247298674995275635854082243140133200432909631602801946952893984621784602607468647271371081344321164059587075955843464266154424529743711088728620303306255950734840619293906028776028558496268305879149011727859972817204589720972061566553684142303936896483556708468554242404458312812421311319630078101240366252068783542662800487881683565948645352736058871079008344583625617326291628762917000232453692105951815327508655191943461079932705249794139451422215149190183576921048626083143730438393858954732168451413475207341704872081141830262170194717652550792673748807657724553015622353230790038573312453405734557142429706192436468459757959789623385064129572384141600193341298020231997372523851655638062458018999092628480067669145426879532103077057436037268131141661098945165382834717720022831688045020545812175634650740031741503855419520125132878900133236806860388701386023494278340696257546214935895023623484059574151188309976545708399536505446654803668579619636375970462306424576645235881883840026332578297139900542716056616488117421724743347724066518565301009773560360736465317196897792030029088284498328637969001926493576462032943468245424569626801474760996509939803309558489475899436359331297044247082764390479872473248878635296143839531326008937559413071368554798335847091969458764661588347498038228486780182848542071087554226419612542736261604156725181153078381564402536041706676898848318331211954277887129407404232999633183900421232575870661289767989643771190607514596729054006949332131343355495985033296463390044892876316269231519401356258033433931612869173707161010387505504831646206168093829545280520731561380266009263635142767960914531204973457250926283112160788383023292)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [422945295689956376278911080241129402691129096200852648582211606017,287759176754973586400646658,6302319152918803731445886881045222765243959735492722202116,3763492480381354743863736440325,275661947511497510402856454,696982703249649489134464017534816590239241,37045314008291889780235,295012731672674566862411277,29856974723800044570495395249559057,19554580314809042693171859540842004,295010370201160965587342870,3464721783543761513018341919429778286863680859391137583421255662867991,51628377713585842445352602770162326549245443994927904450844186,36455018197933184128540,34831632655242214118942,3464754697251131633725906469221618908559324683574694296361429747799583,277154422952952319775224271699652515361,32764840562511371802150,2179001774795568621825156584999,34978918342278345528874,696981374102832883206426034821534257518123,14280529874316782128285604215363117,308303683537808117436683822,28042438110221288937008,27156489905753658496563,680641837260320210849177688211651086849590,227305653569578170133059127,227305653569584767202825784,168822178809387606603971444087015478842,2129486587091277894771578181179,51628377776446855234715809893675656122223637323331962291000892,14929656121781454110424799922886207,31879811277092125316673,3733781917667420008022474757699,696981373615926277933396179854709102351941,10142403264407387126731452154549830,295009779833293012843763271,5665069925587676673362733793092482113867028061,209169109619915558012524126,3783299521305176784648696469087,285334978570979689565918817,85080734113695610434880810926968804964,85080896402689043596751803175309973094,227301668748550679466251881,85080734113695610434880810926969329260,28383270470007238516125229580498714963020646059965481500725471491090978413,2436561009897618968197820126831,77049927280,30992789678531565876414268742538865,29856974740725743986936139279144562,2357324384901914691888170342004,2693894148418124077380078540407,233349544545658172999472760,2297896001934774965064701187705,2287990063768852693607158781562,29856964820279730287453196325000828,301058541308287839143499390,6302382007354300448890149752049832446394078171188688230015,3464771149885929881681484166685297459514899512041417411235180528965250,305895130084535885419648645,10304702164990592849198520632841867,167500902667128020416826783050263828110,85080734143402544010713867017989527187,461828407020607583086941844,273244834714925284021343893,3763492480676610735434146158230,3050424501049698372593137063576,31289353326164872173209,168167626293139806569753700024512583322,2080011867345974132072969990744461946951324,4050661917871631396599383660190,3050424501049698372587767830175,80427868191265314913304215336900892328,84415795567535305761764876140239885995,3763488853161210035830299432621,20040902584573217726409714872489650,85080571794990405781694210867874371255,3070244848864273304883368335032,17525824341162468728607610947966651,222466703393909317098968765,232516856104535910112280808627385040102020311198668643176903254978853386753729,23204334450932379557535878146889411,6302376030908774502415027365599545847048259862179454817989,27599482034482358163142,2416716488878863553430177355464,32617663014660034664138,374785156793719442013099724,769332645005785291386795690161498746432113284383938254,422939670499432397629899874825785357971961538041600691192754247375,422939670229698216295138728742728205579707094422735832540513736401,27599554059083795338963,696978714916545803743622939935099366971093,308304569143664240955299544,2227012519653604516969650643044061765899993,10142413177601617588666006243120861,696981373615926283982157871077299003070174,30506011840789780536712614946051807,30506011840789780536712617361970912,301058836456188616423282401,512603439234571581551155059,6302292201365459282881286188725525234281267128411016828790,3050435381382074904257051629431,3050435381382074908655903446904,3050464403865959064571037161337,6302325137401250398949007734923708157034596976309191481303,93912542674971469777814055067905874122122952153056,6302382007354300410764567276121619114812548328915301996513,70273874367893854317733200516487751566786617608590445240645632220720171803104665936037956488346441727]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5701529209307309051754240341241582749596673052223543716929582245246347592444152989127395533221443456918171871037444956209079881440679525883992291321668171344839082241658121858576951740999087066106197767979509345709324643718394903791153372168465428832593384470168574586915783379877946274454816745728133848252307590266157850185592096108295583125741282698162265648897587412682713225806672676837117746642384240631091499287623310457500718192063573862607110443520357020835416922611602155075607486608885150786045512975423543372741125900648408080227218829617673823225731578063279967305735354537242268272060120117606881740078856940766620034474153930762268593952204165449209640929180299828161469929921399905123523599910162231763361465531925345861899854207294431228452010416538587078514777848163040135059484795236552537418079088685164110069540773748101058631535101405786517942866627964297991806346986130608682179686946854374162261376627901760741618807525055093988062795222071170010604582381120135867114161159714450376641927153857235530646584289937510997626985801554721458876500784165276706702309374702519519098291683866087706450718901231859523995236826896623051560920872554133093907699773938483832147381457301576771944236289424972453936719436978412787972229724520616891639140114201162663820286643901644637662770467592386033094108217875652046634720621770826159210477417807490731272704153488533164783748555168352597729835870556329441978878212336119151677669753571320940431488313086036792877445318133954390794838802871455874608520319537404537758490739858559114923905739624131568578152710368751533274601021604254381835634518382529732157732232489820106249510422182018005602008823769206569351194463805099024838393114120303675379402186115520026664948323077951612555815731428068668628630900579266971609464395841426973858905980914300473628562894503428691752985956548496595855148739224397941945702210033417995018050563265169040574458354001148515847880454162661923726233129675385883001927288975410934357968247562596402713061883315092297379693154649237236461091670670590459703519183252367656481652378068389913961030376056871185928897814384432632779403346734823673375056388234458484054795005923961039298841845914122977479611631575938273157575215724464934700875379111801121721468761868320382309072427451225019352729984587975744673961052049525207417989934394769240788205012473917794960494039407214132304204366706384333488845351160121382338123624204722712378844497006870581697527176154150865104250156720283124937456104790843228605946797819858568151364019547425866570306242066373267274481107862767330169746770766702270808055152614933953709710784933669595623540816824727072282976468344328931342829333950976032062542752919788766494254494301495005137241037918192572902854882093185909804701974473742183759336200008497126926168459794511054448378207978448657230767087013180563302240876600183964679543892068834599201483850203549861873055755732756602291429009043005865150366087348388363296262599514369776890626703943966213703902777753051468906261545698078559229282994459731224016101310584591922583333729925614407996568964735010216280862988368537983694381405421443829837172970743561182118167771921994374218370950698909804189658267063047334)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [769322778486994541367344505459658842075323586875660306,305895129976429699126925331,51628377713585842445352602770000047454495269688920265482213397,44214974365898902536844484252674918008472383723543,2476167837747515529981718927384,3050406367162404153156858976281,3464762926782958611970787719814025697901466498528899293794611777411099,3050387024349290319090063022108,2476167837747515523384649160733,2466271568626570575564973414430,302264220284781517201020959,422945697718706586699875418259400990527007448351570842070566737953,2727457366699836347880255394619714387688939714510350325811807179732495962692786221,29856974740725743968868964479965231,362686601186334227162306609,6302367044865957427803613497593506045122230840746222983219,51628990804599505805976868009746883702513311298434203240536119,422944692965566190644345543892907283079752043609022091312166770747,35049241881443712377145271124760636,51629113452142761069606589531971965588045073918480943972522046,4413800345921787971,17363565088512509717354553282828357,3070237586602492420919582201926,1198400919546586452236937336907,3070166259093691409269766527052,36158464879360094443598,36158356792969037355088,2476113429296366249257584203857,36159095574643086366804,36601619197035313535065,166172485720110228386743467371007907932,550804898609266247932789832295062168526313796029454438,3723878398533872664338930374760,2139393735511203366364064127081,264782501767774641478080619,3070196483124643542324197759086,17931749874120247487606912100472956,10385792160306032874741118528526526,3464754697251131633725906469237956450261294028450303175040015871154367,27585225986602111447124855753578765,307094018911426702230722902,51629113404242043523407373648490861957933519667659731153361312,3464754695844987279223363152029668119743268809353409205922767461325217,162184964348604985494857252019271506338,2069166696128345225447508863867476994955683,33507511276721658901699567054592420,81849667454010906777416687803055242044370350971304,2297850062753611581562071128490,2268149173217337386396398393777,2268149173217337386396398688690,1911609144309572031850236910004,3783299521305122776650427079094,24339961177119318538453712347699640,3723878398533818623346989603257,3723878398533818590357076351418,17850382539125298149991684312832451,362693684952237913229597125,1911606725867474862646596966855,247857539806734889492552137,27585225980556892053241351174396362,1862054061462415769924861598156,37192960029470452226510,3050406367162404153155515980239,769332645005785291386795690161498746125868509722745303,6302319153284179157112166222801190219665317891906240682457,51628794684085314006214050198036137192555109893737947141151194,33649113238778796218843,37340443892473248225756,769326068248444532224258252837672912434095567221987806,51628377713585842445352602769999958316767812043467326871738847,308303831273890294772242912,276876482798848542256011745,454574999820961199659194850,459410555597586292834474467,291385954105702490733386214,233347625940143951204358631,454574999820965605759785448,2387033729835088219379450681833,1238086335987229865071686883818,3723869935610413561351290264043,3723878398533908750318340184556,3050424504739029172934121658861,1238086335986941628096317266416,20528274684314353165447461222390257,19797969280835568923860868998011378,10385792154261403704605976006793715,10142403270453049909069244167625204,33831970449157917228006705197619701,33832327020622881016240913838643702,33832128924828120053757393903426039,20608176124192823071773857920719352,10304672454430092956103678298135033,10385831800987052239343518724266490,10385831800987052239343518724790779,25070296340730316931745904729922044,10304672454427730908151317367921149,10142205168611741242949953351457278,85080409565416877166995646704291879423]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 194798076710363889920860174938814269054837924010416172398010573197790997157683178006735336567398247985667073218715048034164713074497515994565042092138872842792898701407814900034362547096433073790966635601865336944618851235947125219577001961357323402519508206385199121262666410050973269210086249206782465714956944031420697799070764090780118093029587873203173424300386409179595596687910901697226356610467261405263546472205157037907635030396386994008581619998263292777785921648128573737259402622486882974088170389146712326846169265167809276432707430759551281996315754750709046269009336915486115505161468922399045377347104383252232392748588491572765764571397495577411526547282259895170913131377339698119189469692609474531291795604233693660221897630420183101959842313339592998091989414129735272650808301593063546538970697022834782450789564151006714698905206020257512058455349457259323766638157744039078244152164001182127259422999099546305722609697268792796654628434903914481911059442959059825608125909117582551030337858085801081199228108197156991498892046025184034748860559653041226575929579083470737023566227041037068190332038977598486398292419724025440171375032238015653762916305970440821683257426982158524621285211185471734226114822306789360668925915047362195247617625762520749545485297285701032768911429374549596658435151926422735095890573837158228188890909273869887717072153572929753113246480769150691195291548805645041829684108145158491491562654446395568865654847953236512128992202633411377038762501281909765657575831873047399895379438735262089863867909329738638604061019906251265798604224487959683326023425714890125537044499130753636842219272574072094859019828379227092453196468624196470179452364331893802592894754257848213272897920001972544099757660212194429304658924516736513715032323116785608601692591732483115717664030759392791338226534375074780004079702808044803637289360392774950635528715005638611515084741163724302679036557151929103635978183644022145918657668396394194475471510992152764701502484446119059463757409722527996006388900454168998110752289951488971024643841939698164146726831417015709166612780577457057670669167234354562528613277230977218841593228939348079777889881245180274929363977245423406444338843967010260396141735998254707774333790272617735269331298550578711209239978077156707405409467453438297150298224780713141726780448438621426789692770579465832556864138000475771705870398165692197964383129444370372976244697689286079983863710122464639938156717504705544143447304395886807592273241235516255791102237966229239722935688055769800701286790160245262015407807104987043988447653490853000914595840170177456033696903023153429382351420864363122894608973553075460194420540236502216964558479123821488190541167403869274791518900860389473472491269671833703008748161020102902802610192108907853262490641381159503449369386993411195409670844179668064934151492671352800681164213918018860279812257474787866656122756351560244292748432238648042408940226683500886027863973047864591675196140155671092595598109538591021951888122589041422343123846575509957827214799813544964236431605336838350028298944863771959323396590864889502639821611504038755244241265151451609675501352733797638345962275419492369580052)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [83086161774936595842370646887915395584,80427868112026271033429461185101339137,253907698650631607918955630976775789058,80427462463830570631743914838069910019,2052663664323876836022251746954880496638468,9244375313765968602896380110397918853172734368122965006853,60664682252001687756168255950697324383790985523155014730848783,1881862311311949374133654460944,51628377713585842445374385494430049498061874517649819587484178,20203577843105996864890802501655063,276871612173775768615229977,51629088923230987401666577946538682420276710385903294062434849,3783299521305122785448399149604,4090308651047897095822405212709,229723652998932800272767527,284121477454383237738666537,461847149182795861154798123,3464762922363143275650177131806919957418204303100391495611715633453612,3070244840157428127491186432557,307104350925728376260303407,3464769506792147518592513209784649363240684774184192778187614251817523,51629113452142761649627436446595849544430972972373953775835700,430393531643407235837729334,19797890041790804217986280237177401,1267796893830737750308275657274,3733781915305984529824146790971,3464741532812815929417001118599310404827853736882432810769545665354302,422941679662461125155581754561757299225514626956518127691520973376,2337464144601003531920529037889,31288920899224704031299,422939670818191469764495543559075317154514493251779139917097376326,2525695110135119790055116446279,307092838373989933943036488,307089591747032961061231177,6302379017852745890004670246875687192612695640917822315083,696978714916476429529413804364936370362957,265992165457110434103040593,6302292201365459282879956392822271416014143599027590437458,3464748112821882185509259105631287051364171611246796612686274601851477,31803828511904716340441233947302486,308308849382854663074552407,3763492480381246611295070231128,3763488851832612105955277445721,10385792183276066169276841876658780,2505885649293406934004113480285,24502408684908899866776931010026079,2525681805457057358504417729122,2337458098201018027696659274340,80427868161551126602700460879222708840,631635859755516942799583328910709858900585,1197934844983480790348695737090046016690797,37488251812312496773744,307100217071619417765321331,51628623005666408811112817738438311083101603652589909427264160,93912765595281257709178098407695565120959484959548,696978715322273227605948756215245447371581,2047307549526969251736977843374402010094398,32322569069099636366143,249913038346299138246847882733287086912,3050483746679000834445918477121,34481364113432920647118142201961283,307088411101351451642338116,307103760629918017554520902,275666374730075200696228679,227305653569578170133158728,473913974660849086315436873,1822452069906255648387078724427,3464762926782664366838438019573451820421333960425871998705092120714061,33945288098829181295450,28383337859998869714126251063762288295157857096618431017284419140168620909,769331914433481477880996273759676413841736768725359530,6302292201365459282879956392822260535386276756670441167790,85080734143383198392956350007671036847,769331914254906732250668778471009353187880444799327196,28383405286195619180420357412471670015151091476516343836561662302379940863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 197258775606972764231451287391817794835027057762760514825167045110286803425441940951527786418327668012007028148752840826670841496920786707072422990050825923342447692557810154037840151999915951621553790840589403838215412451327892121620023174930346844085954213619620873032936211947284722435452715417606984765900948309841316954428066286669060059763337744652814881241270236970941444952699539416961327571321232261625184070077275242502122647884370853654212838857102402131225813085887265635012873476532235252175906344483987468443223585721191439230697344498994145039969804545540033809001517676844911068756833549810747253551198388974808754950880395245902240439601982975583956564090486393123867563393376946595326039451936899769151997372565844467225064492104365557496698583739026008722284003020740283078680179354078368168995704856462224292607540788729597713826704631453685196800712046712370574303892837641135881917753347479986764177425980198063151732843298945272106557292345573933686094673678827602254608754980104773785619298244113296467621431001137604068205087745396975237594406443355842376468590170686530560338726552515950632391799878300440086680874584592913566620488365226402446545930100740444158167591358651657492086747002062507556348997988594769598116353761661429700243250283497439565336835291604151810951991310298058053939776596989684956954711538958503569824904425446523169781812827446067670038637202911972901707469561500340957912413892409102994293343995180381368639458426132336820981491726069557408207642331619848201106492287126032240684219267230989992107918972040526157525988342124392604795866488902085018256980432918192827032539026220704698450427116616872624995689800617885062366512229371563173969106213587570678132746891047970487777060006415567190875099358289706323160075416973641832055531202515092515242539904006700577820645545072879522749632990221247624426392118614558051338045937210176885435776528216823298273012346173662960747347943494049651932455514639954272367553147511222972910754402194607214317017008449623931490168842950567498465508298402108006674082338038717789135254766762722498726237278104857981083479654400612677021681966663600360425540580927358587503004278515237567804842071967076499049358633316747840351940292122112481279584631508964000486327026784758208806660701471538088252400574921712644891701670832409803585533763615691143752637320893601001854347836920836626263077667738223414053727618057449550390832707535716030221785012926049548003286730023092715988501008880864957303710635768989714298114453881772457231524742373798387935949062138551978998473635523965614218333444372892300975739313739924789034167456233153996336475893491714692666759602216853214466339366888498693355049991779344022577454057976259751239870281719637856506594435316657463820353959978367305080744911876602621218770700035257102817479497179791707373769740158614269893639587726237402050303002838127405472492755007608648853932342777534408502991117340983763016376173952635764984799025917425990841324103081516749483567480372280176161179546107180447424890068193101931647645542661653943943206317518244492878184225429354779352386269750759642986841607416599271964334643418)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10385792160302638583755159471168515,6302382007354300448876192371266727022710432303679303752761,28383405259861319304802766171743486558300041654526859644796909717533662268,1911609144309427916661892881539,305895130102515090966092934,10385851615280202705440965206056076,10385851610443909041100093496532169,1951220803582507877129393446110,769328625876222737719102780551540880302807211280014766,6302292201365503911601583844520377566104007786476144532970,93912230377396493055401868446967494866787876838911]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13632756063141898434171629863007393196378444376785954516047368452661644246143379794814610846548772326009982720719807986647957850220034995710510859815702026407612536870439653408840194875230930742531012789170651409927263413010848198815349768861627600240875562604761481626656685802570313403535819626654135366580376374241052160881424842297477981128326849612568069372500913702649587266738018066892557273323153766143465318120987904691185884156348445465708206386346235972988194349769930625610832834651879051563401282557790137306492488595213209998528172146963859810727720108637203514629171113219572544622971447456005269248450071238590607559006262122442187821908088465286998598498531366833906127510758573342338287267329060707207307154632152407176891899808215152656319559484703662734525380917766151845801250127347928520012908967177688382059699142765778207113871864928159608275253164175271289468276883041088544331984340042909742541046161062070719396153479293982288386153606721084850248936528589010068169025013737398477933806338058710948891699967186819491338543967999566668178352741562886694687473111791104148459155740844089076138347106910148535302999595827289959801094775882370916121995186503502966596902134720258802085944963594506997113560060046593714478217970543986570310770122859533545737053259358263088016960598835663633791867880967347259203131306738647279128899453832331088045173846821595453255499625223257635885466383928926077369800874774888544183778130637583830937115887824210168850549897015106448960721679511411979554496475328760474576688063262094612896077667058471461093801464178972836240315930208701310370088039441093921617512899534045731359185081376864699374795958599618804178170289666424215494920605177175554210253987447654394779374656629354229317036788989375944620535359160754904505254162440919779316959668560240423819303143470004830943244102685613170592215391970651156481343823861039306177573297032227662111674670135957107221833483190533582178837014645750464670920960487821781774023712931684327287060228003225291038201366969279381901380987044097887229020640670771592470262139677208926329558928024440730726329372230816047430535931324080224601373579117605592776423697951097621210704800069951168703862844193955155620900968652487408529622372708217459731823471453116190185981853170994323756004087748105278949285231966128414802658049204707078242487020102581375286909841922747847316420503876238240300844970624418581375884000852570845609201965551140182417934168296130456496321986715639990373581532825065373391934469114491790446528655150135940308188917294749508956973246840087370453050967544858264239298579352911866392998785657788848280989934709521303427403574558289582586683688477788631488725660259372148134166685689564616710464507437970847112193712104302719759152150775433965004581037687840)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3050387024349290323488914841092,10385792160301605530045040577781253,80808025606,162184639830051325739460424228714716688,11463802732333459576475353945603639887089999412,1862055270388235384555915583031,23285474029140240649479316111662651,4090275999424091667344141688381,19797969280835569518415182232165950,3723878398533872686337485446720,3783299521305122741461758975554,295010370147117765495004742,187009140609790470055221368515756602015963670075444800081892954531345984020353667194560071,28383000809649465368498954470120738517716794357617766332855611877207711306,28383000809649465368498954470120738512399395428287769858338520107640299083,1536052951828072502864910342257895433769905217666712218372091585544907125438781394958653005388,78947133716424262745281767742246351050028804902750385330069069,78143664694294767607510786696075769748767703405858988912418382,81960142549409869511922946665386030993837645576296093978107472,79549735483021384098610003526874287090054341085621904725155409,78143664694294767607510786696075769812847413466061960994266706,78947133716424262745281767742246351114108514962953357411917395,82161009804942243296365691926928676255073210890315971000671828,79750602738553757883052748788416932351289906399641781747719765,15603719710692604797643212551598294357710863218016339940301829097643272163531371519574,81960142549409869511922946665386149844546701831381272529116759,45169180348123860853196642395392750225962250096071009309813759613272792664,232513542632648420298743435024345371692654661886548516412840441632377167617625,1230497555377899589924643488996487102600583906089407629903422103916260589685650539353391439450,28383000809649465368498954470120760298446733328863340991770270427705908827,28383000809649465368498954470120760306423074958299242373171404378359406175,28383000809649465368498954470656016307466176639335941303851662601108004448,51629088899283916315780859072931305970236939154430015470739088,29856974723800339718409384119148178,56377825827973983313560,3464738239794268521097054202912715562159319127848756924953287708909209,232513542632648420298743435019229268364880291890520804079609250689519047548571,28383000809649465368498954470477610341224578934129783447837732422098820764,37487819466750417215136,1911606726310214734813867056802,5709649635920062369688077963029934654043496099,3464771149886101521182061146237433594381940346670573005827223798062767,372361697218184384223157936,31732093114755835895476,3070215825937757376390993780411,45169180348123860853196642395392750223967434546729033000096962711986052798,31879288760580645822144,6302292212328238204109306601887055921721250458171424022209,13827638161251022980858019092080544924147719874,28383108710327235465107018144181933366463298238890469210887074149643493059,16415341244740042831715561625322480512411410118,232516966451576220973645822250087602647699227427476553018875050962044459589400,2179031998088632935745348804391,1822452069906183584194627411752,1208826539343171935518875293334841816457001,28558900509164714169720502517014315,28558900509164714169729298610036525,225978171361483540854559363726930714423,28383000809649465368498954470120640494460181542457496770026733133638016827,81960142549409869511922946665386149856636550665611494661988156,7871981641220906821822488736040888432107445163544127840530990523468618740002253303509314444964561226024820541,232516304045699779346333534753249561786520986993615018639436603777528647556926,304682955638128525574446911,2773151323824055724554484129600,28383000809650068092904110267028174234187929540594988758788802360414478149,85080896402679373814301015759250825040,6302340107563904258260338980767430816251851666691888422742,233350430457776687796887383,28383405259865537590734718293485956788346056802645709875296188010610466648,2466209908982101217058854051673,28559841361730819590242289916092252,226094661426368320423239518,28383000857370302930560439099397085059133215839458932504905419337537855327,30992789678531565876379096182628192,51628377713585842445352604764247709130983774072891124068294497,2179001771548887610657066884962,3763492480381156550302202994531,51629113404235466632234913393282691375147812253032380326387560,374793864665728548914569066,1260185640645902907242815131148271986925610843676155761,6302328130556603652638184378329524807342191613689657204681,37635303532075701673932,308310325320560923475386317,305890112173789270858407886,308310767249662008489844687,301054999191141112865398736,454574852247034997724979153,1267796893239991584389442707410,3723869934872273547237672099795,10142205125085246017967721440157652,10142413177598518121249085675249621,71786750255154611560057517348058439638,84415795567515961472821514555293179863,6302385008913555742493996611767196888637612599940539129818,3464738239794881570201061630038862786445365332084030116562800299384796,10385792179651207171816620146728926,148883677782597999560405806020672298977,28383135660400473022381030613610628555460889589591341429945720228613103587,1904750941246655859087306219719435823047690608523143501304238716825379099312857061,2794064042660597811600219469724646185876941323619207667273107892914651774390050791,307094018911567440793739240,10884026937243897532069148304969246812118622187,2268149173217337386396398952428,31584104809011551576045,32026826666780580814830,37487819466751490957296,1219712915979296354785216292076574547288052,29856974740725743986920746115440630,2003731464733331161547426011440470208225273,3773396000990839734438347644922,28383000809649666358393048077577819471096937137624344905126667177919160319]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 30833947659090946715590005115189637240016589764495250171685268389790437338957340698109351673148721722211129109702802539296730422168647685989373519810136226555311008593840326141305499049515206223605202669909608148614642260731295086193117247379328709049724649289801413489293348021527572287854865644332248377544456795709723673329423164960095994881266664580395371645433178914613792703206771784515019630981608625474098833729501837294680357917671914871825436783561782099329062338253899935388112721970062218464023514707639178575578245902768881743695929950552768436264083610173088831004234748740589920142092521179347754159808881853571353095940743137329250085368945927854711008490302805702073689487707162300376768260198802802773279756570843487752459833502666841140924737982279615248649266166490355564255705025847706208820830086870715659856815004998147139251521975722883156708705559462249194381257946609566695617395676465564624618604097046237354967228856706172408149473139952717424004412248462729389053153181506935981016446625292508937418983072316695588802310544489506490101405890653545098664777511353806373806960629431340138445310441014660074384502719224587600770707500409932867844484515468331887690095473444516083837074013272276508900914125590679097999732116620993733171228831273874620739574017658337049194457838856479563681122205222272340409510118348070852632950889494580124442636696094876933791274858966839898528933107726477965241162747958010023390175648225506482891448577034057243409964710357205087985119199930780594213629556075307604034296925132048393341314012093812879580696506448516544057521247829294185398722342681870239434163979454036638386139227235801182176932335025047302404938481002871504425009533310671233272674616730562265642402287300111248368895929697393133419954248559043379022736951400914938316508507590764734859144559191476580311386260017220081211714488564262165852186263972697446678740893495452337560208785174508660402701322906037829341336343584450902883977241039336448463432063662944270389236843824778316607619699332362159985539097510719113170974566755386541196598943358533403343467071151417625612036201325377075581167823714661406031240636700064316979402845326051191788756032448692698094390120967561988886758311158998755227047456145056556378345645975036900679402952919359067920204442710767156591220923642730371368280626315372839270202599993741992206668755600350185528625907155435679354052781004850943777230721387616118948051796362703019724885246491950839666855875967094318899551857305832054593318830562964536842394562163499999751619308542526119601084222351311880844261069978988188091891210685425332821354938707818254460290519076689979073362901365707981673090369856902509773292074829224688839697165558848961195905442465720657287545773498459791757833252673584789635948234039169125563422755678336856870528007983912498056727811447616587386319271580696810340133547064154540322619010010959666969719499875708537323268272134520413734259272096146395179265572836203657266028729763878278962645503193701768983495812214726766753878509684016748734543926194778275641013847903360450586857402283601964967237867320248699911373224581403456212882456746199970185387400626979817474511651634407369417126134776850035440806283414493294786188993140536388541864468223697118739753897729388530796836112946085262456365263973680703922497481582513177363304240429510425478592185)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2047303561842684755108614097231221586862083,37488251812315718524934,307094019379952797156548617,19797979183146072394007623774642186,2179007819572727036320462282809,36602375751213432479846,25070296340731054747410672606912677,422941679662419220980725411341922681254612097050946455726269571242,34093510653339893309611,10304672444757948457363901308772524,1904750943897007349262536848306940994247640903457050154768222791014412127756001454,127825671869993818502293197225505736814620847653726786887650905976910196318624474892280001,769322778486994541368074711833979259870257160704663806,3723878398533872721526152503552,303474179122051077823406337,276868955662447781113241859,1911609144309572031849968476420,6302331123713072036151403083048916173002835004401397440773,220050179775927045487796494,422940675326108632210397309421517897382361617231910729034235289875,308310325320560923475484948,10142205174656370341023099225153814,28383378326251564064238232633533254543584640373532486150715850419720331548,15603942068597680293820316235290208624519724162503464252963536747250837745828294467880,2297839181240535336194228265257,363905563421972193062297898,34978215690567396073781,1904773560975485087706980128411163282674073624775128537438389837896887833766306119,28383337886331563338278540633099837887291563859969176966616307891174809995,3464721784347475734435471948724333539714615587356335234107309980819869,9991561511372791258709845510002636317695386016,28383337896205193602824236515824988588972953060141798807363560092636455372,26861197856777990480335,232516303964828166867177804865623031923823656205598001193887217023824195658239]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 25770461635503841410681539534785760622906236522355248002537681258073479486352824725298347057592025775864080829747216423088284754004028995694681361548772096727745397162835148990129049861617550966531969561949071993578721645057110258626796331281882764698561938192881039597911459698019990466086031465664546384786498675304249580676612785048856809567560166558564793257210002305613546129533528189022561839618516014707808347612728498556645375436819062330884254594317361834170056521619759871064082564047535364737720516715543983692743033360711328665319526740934485773656672446789108941217643190267299973452489824607363329709160972901739287486953250783804116385071919054460483368346424046983512783223256171516424098762307352287287518933530588653447504527472648707574520674569519139823316963899358653904185959461086722896756135511608092686726874902188887173092327541897056663373167757157029762360496150663458943454942694406513043724778115337874262572806473937822658164436391005896683859024398586306509195083841375039954093261867005186798357467444311501589623812228195386045820259475852153885290697403428264215984520070463954091171229871153281848289185535822531286106568635760284356935739654460989698773469009797836239101594774730624288289469122135833012047582626339034555278394965497353284429721388780840973675523907162836571977237580613922289606586521021138240373883133743708614649671221786767887327242732684956539050619527454213953764178387189417113908867341330687344746313559784648872749906157362002999109713486473556325313338683025055781765372570063288856768447918181577176270334933273255013305534089370269079982925395564586392074567344092221305190094034585938108065839508159425922331829618171710112068631570513312775732953609030441079725612027361391795118195705867593009618603594869543341991927061106130620450116074481958436997340184378133059915148994620842755840114970188342387838264409727978929809312143021041241636351438811830130280162360197928068981047445729740454322236862342198340990152495607864624544366936284732005674661236565822058560275568528519274026988274047832612905152454037689358546818435774615700460063396212727082153344734040600870729330336965093931401303458785916616269150626519226728981050446254700833766550059128072115555918488834848136603304458941960835193473795396248341061055977100876602308084660922721151432505849184665252140753953265498357349901326893838061809100758755203632374854259261469085625880484104743438380522290285475141976279152106384906044806086475058427109073026378732308769510524727989383672576098923004731352933213901405312817726397197354374590235766619324464674056663570773029945353085097811822003714059247328082487585292157095864909524380207943259021604372736052489269466167583408398825848417437380768578949801894997403565101842032067052166810162963434157818479337127415747530890361138169633090741099243514867240913589718491765766027753677245786679552742284934949602393645543982565378338529866105442036054)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2297893584083135722607916261926,696982703574227486887171208517129172656684,33797804220431612355117,2456293086350975039905994547856,15416493386689754300513593473180321,2109692848188682590625582424740,308304569143664237196780197,299847253404458927903122087,2139382855178826843498389611257,29856964820279730287453195519697658,15254075620891415865506705872921340,32321794410379967865599,83085918475215905487503445102160290560,696981373615975810048128034555024592478978,85080896432400815826639827832340390662,28559841361730819590233493823071002,1911605516941655248017153762076,1911601888835922722440712463133,1238062155109366094078000538398,2416744297419774144175472288543,30507259837898603319098197885756192,1881894954818214500703236727588,307103759801312864211084071,2416739461273719729719708132136,2545510602617765359977329206058,422945697620587947909701057121435176410136185456590101431740441394,307104350853677382245065541,304685908162022014688338789,299846663108639773104448359,307103759801255671084262248,15603942085787777233597044156860365086065563816739346466126568322603358345829369160645,6302292201365459282887267714726366810941687505823944942557,691534197289249229637114900060025834218465,51628377713585842445352602769999958320394294012000519819109346,256314706512429849740223459,299836037099420410060481509,15603719732404284205160348370542839519202339989864153258068131247149022964621375874024,1723420495164287605364203070441,85080409535713575534448358878604600299,15603949491956150959280866425945083293492416148679733465698744589319075709790694155254,123350977154917177450747588382433364233038031890510175376193690539554506632462182120858623]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 53124163600832310413695325053902485143198352759592487340883983363212866937157739087645374120037325409650839493984623713232086906958451322500226501626971138847940009079037058732997479855858501302625956913475994254454221145031372398581673824347965731702408209626209161673433607851647842381344304550612425695857635266514539960967920595815619525145099220296192584311686723546694128350219718750183919478142003317377589869463634123379847500179676060620397652486325426712844657409412355628243873682317235757091694545714233280707860626212076418390419977791159718337687867322330802641413540372307097348480139850481191369680069639036728564299194483294457229130815303676569138423568036286752784896922810966064742391300460988920964219815580599900455846583371283875711871508269942384959110900578667360075934953853645661305507254129773484208451259962539095191252475932718372727150504940035490791867155818430058650583955019261064716928322642261251293745483826496237548920694333991414830818701312554179443294441583094899244937484525575585577303429753699291057503828869320584932254370209937279041466505323948705524789391987641591266971362696014783060482419860558568764617797330206745928382626112630326341115017904231098960432836950846135990373450725833138970732065477386682151830870960391327996983084888367700343376037605834467465184618551214684376524466357061426338470810269951469678319935859741494183082887729438502722925191785541737060402218559510106890128216397652132720960836743444684777366590230349592425764854698426980350151232638989194537756251729257072066006184106498184594767826301234689943678912063349114098794696488083282677161592456779551713171116840159153675971716794479997504713187859044860380916727255877385984623438152698276197583948023960632388780404777531626887237003050547937240465103821296266168519642280953333360430464468705604131873070264763240529304698296970306978693133681371038109586497657746363605022403455286780848307947577184438126615444636415424841836023380874478686474851987237724782202748836262581536521405523957601603511803746740205042827798038780829438558717929450365622814284475662118024394139370346651301190257308757369927552998532710095293042544202987855750779536567420959663940348467072905728750011048035347733732118594850377853115036759358358865790239047159819550503333773373116953878758775922978291824482186298893487678762256412759566092952254966770973487237842128948640636740707687585390178410079881244242527198005373408921216013085655612865324672099302324539520727135024116477113318882564608074229693398677082144501033433977084278823864983420466066363153543664039829219753191100251172577760310041949606249805367387445878608026629366167203385293091447522017506882047141556150423112212733153176453606922574994549678971341291235870160948603839012719789892796705500014444676267999422291085484406519962360943146416162670664150559537359048451880208851681902359814232385233014218915372728355758469118815322150226495570708512175635529543097571100627025746949759679895121005368816680852555381)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [550802340579949393653063058530078807986977064938448025,1904750941246655859087306219722430440259480672040900682099581967416294974840579239,302266138205665051009983665,4558181610442859699,577740738759210812852592736577330068018700266103186629,6302292201365459282887267714726366816845654415727532451017,85080409535702692103018822832827573452,301058836564314606005331149,37488324078818039473358,227301668748563888369738959,3723877189607710771740029986008,302259497341767516307956953,280497946928776286155482330,2179001770811017834515887465692,3464721780731350207370816079518780105061685662289171758445868808053981,299844891680778949317240030,33832327020621847998572786104050912,85080896313541645766305691673683797218,2466271569954772120498770584803,2129479333536252114007060915428,1822467786679834455706182001896,3464769509604289096045746816403948583695167294017782466352334499128554,51628623005666408811112817738438301174745586091089193535448299,295009337021345648611599596,211586961295182409473631469,3723878399419406447471489754350,37634745028551598253296,227305653569562776970372337,31584104822205691110642,287759176754980183470482675,2179031998089119331102979892468,24989077542822274558659703529972981,3773396000990839699253975033078,51628770125240159125727539137183061259371171453197071892784375,16772011610451488073078474793501454906436494585,10385792145795528748373012304930042,17083372730348448375021613381320270106566731009,20284727257128865654763462301918468,3080137487223749159026731197701,658865096222845454934085231954108244075784,84415795567515961472821507958223414537,302259940063625285337195786,85080409565408418376039506800398017805,12133042815827785082950561706269047261133055251,45059722964655229255630294314139450533403625374752017230690746735439291669,2060165572996939028769177806102,295012731564574960190137624,33832327020622881016240913838122265,167502525477800362327216089487285265691,2337507670653596796545680418078,4120010747443595235205391852831,186099789856426993671364690478036198688,22717259500327316129411219466265889,528176726389724575761953505603520090121509,2416735833167969238120587765031,85080409565408413800796561580231370026,37488323869908682712365,2416744297419774144179230385454,51629088923230987401666577946538682420276709989586526853834032,696981374102832873534429055931778861933890,51628377713585842445412497118875781111674661938514545994868058,28383000809649465368531883565474042805048634503592772330267654346514867551,51629137924164120352624952017069686312380878918839897661089161,422939670229701209450491993318280998272667221847980359116059288998,1911606726310358865399400900007,51628377713585842445412497118875820735434704325229859985139134,2282766888389912916975994400189132298982254901755710766130419574811390030729422287,2238262017524308267525474162863482802893272002433499368514221464805280402383283672,422939670229695221312819176397830398866826740456671303366980380136,51628377713585842445412503101781441421443950545834058699941353,422939670229695222043659257945739505166950123742902620299106428408,232516856279754165662556304338313125906243228077155773242645209028549901788667,104507358837591858414913720089318975727203531335167]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 71827981685713644776006923546973898518175015946302718277588370613453579561944809661302118964077160589801482604594575691319077938213914009804673790131609190934641996630585979396302204243105702954593388320752444024562015714811898750811396715168955152175655324037632054051454809689091334210068932580387473022118004694959976217064169023586157808916269908996978221553637830254580227993050984424909659298384718882845206701849656515562666060655086621665167888627236249551708677898385531929187927446159052507041882581584583865254018206382772844288841760169837640514302872281069521236322055994223922376903406945165215558633993686223750233151507513164242575404490744257899742365239118124941991236417349984768355668500317874654273153566351529784847975981491993537249262237423463334103020584781489770315663348572781157791396067912832764763506326978991111139699238664764125085361609081588251725515061332311849493683953204635022514509117891160678453767174915981573070945972946970423348505234805661401904470780221304892190997943932720252957060709705809015201801872490163008098433705895332544081471733117514220967835386078716620879151127799564033863523604177150533741533443812792887610608983901287025845908261074809430788502781013688815717611758828235968873838565148533611013737192529697529313314773935964329754784330736092860433455318221847735730323966792530467386078863593385786227421647324044335048036963783077806884012450958448339415232896502142763039205240398452749672748879614402847624481651168761703208781562325480520824490103011254327183304745732513038035850720169690599491727367032475210640274079204799978242274225868780776058523985797311375907544994806186836900340160118896314924714524413336766920436084546058071496244382654668786028865805680472806301462397444585654500884332897813830231699892430435698218288270041985941091049135247792931065568091421204685370291972933607274349674155541472402005934221300998043324661800938028965459395999365233819211689939775296597399055091188451927992576768405756418332663827907525067921052180042131658206721640002433851067474745674770523516105367595427402950344108526126573240468234758176893995484075910154508277038898750405402905961527492649083934700719766596074189736972465555548606847351529826040631024564461646079457201680975842549992831059441719855824066051936171999912151660086159308339348426843508552525500699887621951516511374759018392689423257282242855177455992248636036014768775347541206507919309108010136909685490491111194985277817562282877416460617816124861341113658792127877178156543356760531544661915082006729078782772780442950499552892531172483182679123843792486884698755622862555581598259351336910170803367420718741128541271550699887941599957724992276977964296702624535646896437175187192489931374041944937303935873771559896915993051560079459080964831955871720067352501075469167834643235619270547874401187899145767526878443101797755423289786252916114577458204782336556601253256103011268862960730376633792861406105197866619602268661647216647112215968177102472596824733278609943788350003446526283629620)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769322778486994541368074672205384102627246706662811329,3723878398533530386368936191682,17083372730348448582996749793590351362612963018,3050406370851734953498916988785,3050406367162404157555710797682,2693923160129055651053305276275,769322778486994541368074672205384103095638661438646209,34535439787401395218370,275661653156333624854226883,30107680711777067640772,166172485690399667443894345171471869895,167502525477800362327216208232658151368,646734919404947560409348301242157624160026169135928827508011706316,640152901175662736240728424511928222140095225673394508054617270221,673062992322086857083827808163075232239749942986066105321589450702,653316937634232384577968177972387026179957112598463146961406142415,37192960029468032149456,166172485720110228386743445378624301013,28383000809649465368531883565474031910695413103377981313670329606177728470,232513542632648420299013190168363269412418818715082403527850810538257575847895,304684728561435151879808984,370025925411830668109386894507077074794852736573519659526045496713570616420313,34978161645170424457178,15253956775020424180203468629649371,15416493386689754300491601089570780,232513542632648420299013190168362734036605812720044953459347951409914836035549,20284727257128865654763457466509278,167502525477800362327216087286110660575,36602159508052907960289,2786699488504505028417515519463626535333409091461325016640947943498075263172650986,3723878398533818651929459992555,28383000809649465368531883565473966569168587505595053504287587869999114220,232513542632648420299013190168362734134619762870660330847700004381790012844013,1536052951828072502864910490557355389203652122766630337234947188736660119159306652211240478702,671417487764765651041672838980517881734826450536702201005528590319,645089414847626354367193332059600273655102676686564923191950845936,653316937634232384577968177972387026180016356014732822508693891057,671417487764765651041672838980517881734831286830348527474970994674,651671433076911178535813208789829675675038456442745569114787686387,640152901175662736240728424511928222140159305383310510071347423220,646734919404947560409348301242157624160090248845844829524741859317,15603719710692604797661315513214791829170927638216098442167939499835993601402158524407,671417487764765651041672838980517881853681995886639637052494456824,232513542632648420299013190168363358680741803546974121060383533871740279334905,28383000809649465368531883565473966571827368055332624933954153943352354810,28383000809649465368531883565474010132623605605148579973836502020219643900,28383000809649465368531883565473966571828341749682783741513409783844317181,453176586141194673261052631326029673815260759590741696495312883598345405738573243894512141939186809797301221151877119]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2880280790148691397043086062231765930711065941013825788692773705856751692823589289660727694061509552491606889369727284161541080022231430126399277767310242191427730315755683493888302434854037035417821076851459937215429244622710511786708714236052080696578551796600581449352974369970626355924780961578149077734085939837410857339015574724770666474163163510760038345087521674523336274165668173184358898608410458680340630994578802105309466279310095047970656433196546419153068608616571200100362374116827645278261537750699016961915215458901505457588006578999270474135076993584775334119320129802193797040379664411343845772279309706616868297767438933422624054884094173072433951191976607868348586820636080508785689539045293947485502454475640393677462652553424074994324386046903082394936454484340632093971676282963346296137469688272170636142661731520464723856129721688022538154275374983044817287924081843994747467247377638249753237693001338496843002915615410546210291812594361180777971772913844566520571982033778541701697140822261530090927072418743620370394995921953076787903206293012354082793091501017925795242863119976631018534393233119680883889921122713643513817274598041456272358511407976689392258363318409118225958828981216148394904317452322245305184682234251272839789474009904609270983782718985773803919159251612529515504474596117764791927518191473599625433878937958013422675450396632573106040946671587924123050317799938335293774555556622887869691300210540582385338020360992685169144273139531176195733794472728959670892694126006542293439700401801780555175796583294443810452550555333636126985271524384957314662142006490860958191184284824305917006464149378774505914348386503802012261709395701499643785726228760553258343674909524876793616818049948125067116120817481763667523911263318489458909208250160984750342462214370830508026857989979896380111454523824492665322541443776457181719164234986480399749570060655819090494237206857333498465425545887120100384782033240015392380578657842372275036691293174371200907973534361831671491340248805187543226824907649367121404264107602907537916350656567117794266674868842811401603671954736787710838987059797347868618861478846220025353828109939118322258619816210123019621254509453357048027342778345725278402577465349815831955116089615475938801730937846908927713446566928566344747982434662403237674156289587625448809540419996390263404604965163887529888689390540251306675224119977640471293668129737727279619961668879536639699330571728093156277107404980156889092469824760152989297831157369421860789002426663743321592373367307923141795276408817527446767736358827764720338067380090855331249667133929877830499917703461279082473738327754777830559439619624855079863448418185984336117513645496064990655398534719880984338365024223653099204600872327491178313044361270779768696840437774881165067699203673384615182194544054687879723964995073890669515638647551644954792311801136318950330761542956449979880535129474075804356239507355805207768396886690415102663597449821429179827674590245684912)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [55319407487938802888312088784915731666901948192229210997962998478087844543745536329242373577430217326618541697024,28383000809649465368531883565474031910695656581430957461787722721137010689,1904750941246655859089516053859232634134187326289911127081023104348540874495928323,1904750941246655859089516053859232999688046187381649352406276791169367164818040841,369129250526455638062123371025450043648080259653489661403753324312546193451018,34535439787402737395723,2080011867345974132076659447647800379877389,2416744296976998177245586827279,4090275999424091673941211457552,232513542632648420299013190168363358680741803546974118641793988833143000377361,232513542888777787668673545902224380604228945745895978063909853171309958408232,79549735483021384098610010838602255331426035549290779326556204,10385851581423638838244436716857537,24502408684907866849108803275139279,51628377770457986632706936159170461313817210550478931265595626,10304583307029900516083011270191340,162184639830034396645680959728705972462,28383000809649465368531883565473966569165909970026171167987835273522325743,380875801507919948475707474763703135332771840765590632984794644793442352015600,22828264234593563239162766921230206386047789971865843425113782175188615674458919807221,232513542632648420299013190168363269466866655878493460619597865559977035573497,310730685590804238764615930,3050356800613450082207563688188,2179012655275465051884344224113,187009140832139325450115696799834237001555405954548719975078276452487559327285769620564389,422945697718682639628789527092686280166802876190228957233144932814,279812878904908067903166835543838960081,33832178442429691468968392284318163,422945697007496941554919164178573327675229753438621166603456489941,270826244899602522196093398,3783299521305050683868794792407,64474454409112588224182001187087493592,6302310171625420832587507987097957985344602350107686775257,6302310171625420832587507987097957985344350148528554027482,6302310171625420832587507987097957986230226209630840072667,6302310171625420832587507987097957985344422206122591955420,34683500108955326228959,34683752310534458976736,34093276356190658505185,26861197825991664904677,265992165457110434102782439,287759176754973586400717288,276876482906941517497281001,3644649025913052998198540937706,85080734054259980406329507454762232299,15603719710692604797661315513214833738827396468565718841332092322333848222801163233772,340173277405335086476747499934524723551441539485025026445428161698253333375469,588061104027466789758089083147088388434415,301057655846588686485727728,232513542632648420299013190168363269466866655472805606102223431768350522485235,28383000829396725456099936382762608955658257254757260263300451253427284472,28383000852433789258596820972932177511461164324515562382170569340307810811,28383149140367981373721721852290002032216621853723565683487114726907226622,422939670744631683802843664483391686537739430621838138961602816511]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 103287216985225665773320219669915710131462078737445124926097282805618155596482879049826206871108456758074117103578147205877054931878147673002115512128254181161167900438753478094497395429915053877641226497361396713174500001413046795335196228954754008929984287370208389510424089961201076363385394070671709509431798936862159488260770265142490651710358562925198104181492612806616947827897099473790159341376267567946358329291713688639057343567195438859398211335341217261462033782853179703237071717218904529170545128446122907990677904893594061843245524910281569433924890677594310540819992335258455181895984549343820180023991722051526034413233488560435486621689329902098586255383033395042685101141958759112762757907320789629211436300040234336389758388982694710300390520031412591319248544289429512940271755459181414160952879603664567768667949783740202612854989315519851746228748503401351040646614617134405272942927236598033761557673076711824808272664877679871525610306482732379089638678977514804535233735680500427605498411790667956665970784349605640300656784172860049304307109534161236906344459358485735329710220273720707883016341636636907383657994470866385368361424741314122760355792308877910273580823299061778989493205206393620453221806228291888790228792617688335451889627447213506311771683128519696222997701273986813500805334018587645634657354242863091922490820350926229845858855322493978482304547922943082884481497774573234275456727438334348909054317189096450729916716438106819137231945549384703162450074784589208167727737058921670600845421852497540523461185065971428597872386745687770174745870407975351306526098639328946277730694261890838810278917929225991247758433568542862655769232153194050353496496974051341732225446816545083580258954533678769132214533281561961522229666363003285012516810246748156100814547247852826995115828818496648358694263324934947863493692609970788264182682643751905690359123687257111162107946381518808275998954046532312751746732100349585323215278602934121453398515093889305013244422178239981131568677898388183763853387012793890524364996718249480385945054978794914544687747004704638824964473470275677551154593403549427248311482963645169790039481162993071666825169661874101482625345588774641803147058788592405729264962057917332374351053352505683724124875249752708652585013157773097290419002381339279516360859889020600087760854583201579586828530403348880588772364361999228973460310791239694726394959256419632447295941319560062702395956311640592426583181487699728281247723693640706233208307742304983145163523664690667770912435249138224199004547050688221834822859256306372571858399765229361232143674784717465685216352590486225167530655511975326010046390816477938351054885798592579610697935150220839521864365418664797927348707662674492041437869689225667578176053695028447396885509975780107949656518437451099954645423700879482682104579991155079702664038354349900055188769651099855977223294281828684467640256366271848149112087161548191553549853725716590275636299001900073937002919644748113215431296744682879229700)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422939670229695221312819176401156389850183641230658885591393118757,301058541290275639657802279,165506330457177641579229992759609928236,14929656102436279525083733486217792,34977621147236389268089,28383000809649465368531883565473966569168587505595053504287565877350640287,85080409535702688561225941883231546064,51628377713585842445412497119281785870383745267405616504384249,1904750941246655859089516053859231903026518629360910821461961220914418224551176954,2816296123794162521121545368601458282394808253951182219771808631572523833690958589,2476144861367694263810945624830,20609404267112320910197603803015935,1257883702847082989287178283785,305895129976396709213678346,691534197289249229637114900053428764453643,3644649027093734699704593591054,422944893857326678587709758719347376956819269912188273617752468242,422944893857326678587709769609048138112552339744627106593797221139,422939670720111755148989442749658377492247309652344171115331201812,36602375933722696133398,2456343868614204546025544919832,307104351286022946472635161,51628524925955447460556865430306580769175025140447807960001308,51628990873446097569697984684164714035516431302563138110761758,422945697718667662525117933166004416662095703274771311790413589279,253907698650631608804507435111357590307,36454243479822439197478,51628623005671524557487092855679507206081239203958175690926887,1862087911828140880508190337832,3464762923568592079976552396261892843925146787344742945945651831384873,4129919103461084667325418220330,51629088914249694330918258662405718613566031237778593088285485,422945496459108248794452606538044886495860042343416529879985040174,422941679662470113757141818877787861878172912080463502435069209391,51628377713585842445412497119038396962390675154025316587678626,15603912434870528210605813431941333718544331762638401147256476214997556879703032474540,3464769504381348040546788157494388480096083874036655480195928128498683,38633470944425751589443596469536681220189331972151293162480582155393836748391520204896586728206413998248250059775]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 55184586922779808382817728331502643072768315595036743042472884234961628127763852779281245479079883997694887144319160527211667326731931549627220714298687413093119390593819392072746165668083798203453596616753304268110330464625695571033713901313593611177211690144548571136236594335988315939827666811006761029311058821928212898803909689837117517942983837086808763814756077542864025097087399476378841338074020602327674672648938736234758968547435061801535970285377249466982647038336425536364173653429311413728877836251092969905383690512383915008509251599937792298939640576432647652320555851877855003259191810892760581211794957944960273209704769045971951887259918844253360998038065248161259068570705660720631266253899924082454282561163896387466873841600667068047227366461457748138741272797615334662908342353069453004078568139061021644432709054858897844698468432333172645474378769343055424199550558837319568944733787770297566100584202499084497742465112086783624718505964758850631841545250852418945651152827541881893293673052345160445899425735757301835131097914443326235025730519034049891322975225605851782808382646136248182099317789145714898471545804777563662263137706471159266169175799550281569522225723312447422185816592703163129697887094982203247023440573698684169575303328039989315370738212312150816032144528669699756180497104959612481958505828729513352423705017500588402554098061586378972894053583683661680191498552000074799087077314119688329939374259071667864396945985711733631471839677303090272860855544018843665383036008235518116412505456700674469970977942738683317550292056326937441476481558272383242386005167786282948427037686875049568929570988286568790639221219821256708526968443050775856239367370873868417797085060535448132234630107500782727322245931362198204895567171656505844376409757609077940819341703974153068752480121656696976548712910332262913765021221911049739706072417236691503386970982640756111223657538561834091485549209872158468572158856435274382362168104134939581134868632772338157431964658194618392309062508438281668122521964126914654486885855482404248998807482667867454533243532046931632923899654654828287185507109454840434998698308927670807444356721586549673510863155535678659853935428448212576929164360287382437381940073313590450775696693280210729057652307314731564658411026745808927937400474579301601161311597701727387468398939602292587259604331736192138675192067932336568135057079262038901898454147032845671365454733403074934292804186416550654549453376672744591157985041848483024816361404036273229182019841613487746872144904174987284251866234591179334630868352932435561261420733108748218931214695413713758913965904104933743323393266635758828271727467156203495767635261958316693014491055263342829083023322614721544963528790667807855077830873204562427625482310116912650799785612085658580382945698603769479717203036630824999810902828964554636590124232389772207861067488201759285923314258979991911810806369501117271207458134646605375226328)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2179001770811017847710027000859,51629088884306812644181484549964817539963703527241492202269880,422944692818431650387718142193916030053173323502277812036822117564,696981374102783342633197795423546388786376,46493628113759759335413510102991105387301250133076013701756931980907523275,769324241371310745010348169497043765498340442499361996,255111833098654743228493008,307104349664727077663747282,37488324131594597608659,32470161148235592412373,642526221317092234733374724950148107414742,302259497341767511475596505,143573987278232572819075323381236411611,7870416797987228882221728076180700,33507709397909322960942432741174494,1548275167686079419382521164687811658341636353396900031004124196485158740949928619010254187751,189001529928557537908008713206161149466882770156875087882799369085203252598615978506005742,2525681805752205270285135588592,1904750941246655859089516053859231903026518629360910821457124041896433811088223474,51629088884314120420004305366397529397822267053779635129298170,3464769504381348040546788202123102796631545889956160504065148954356990,422944893857326674568446451588173168157829510306680730167585189119,3050424504739119251528302046465,1904769038509607352484522703884343161883138907424683343238356712586177619296529669,167502525477797944032098395521333767430,51628377713585842445412497119281785878848734761902045226347783,422945697007496941554919164178573327675226127251692320255261289738,232516303856975216162116676039348571871158162751630018967090746390205766577428,3464762922363118755721523277585188882321702046865822083906398355467616,3464771149885414945217897792950872700315373191767975246472934872329654,233350282343354756218891713,1159804610209438575586468366589166977461700,28383405259861319231225018719853549160984510821910424027829128203476938183,1904778086202034358912462413836510138540309145681754768755224870011446671744708081,1548275167686079419382521164687811658341636356320126324006950999414801650892327708342428249593,14051836883492774722367552717955777364061176143952083567668697093299524624078726101815387518938623]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 22199380275687970496490354601258721100786583491530694192121617200234371191419336560361056618779831473292669884621114722305291440843927211753810617680416918950633580313528750798553142764262491910097981414699643189057075045105383543529067619730895051733014827335471105330079850829403991994167195813793874486979736346025312246225696450414853888189435519946106226590005894436802220544196867774411973437747437765577671313266574028113001417184686120408574007431609434555223653751560670904441604179633211640334090868839138284413816624058386290160029306043011198559936705713375095991005729560552660480340140991906703830507429510935429579875269239282052433709929430270020344828833824309058668558181839446680191518360470403990504117825936155501817846612617758130937899193244788603736020235767339031999591141164048415736037093664372598521108317023773498849070589361989360045552111798497282660578135234136321647473563906862933949639359970948381032165992875529464778818375769265621954049078842410537371152370807474575876488701175785847710307119277029193314745243407790253503699157806932971432198474430849760134581869821706183318986201483580945055820246072188914866963262761231253960765294469419218504031418190200426805962144236690473064385489427162153558832891126905063395477093884367439709700699248694754125977978644209667783654527642327976513797463328522793712827507199864977706287392557408747165265962687824976984174158965303327289145042480192890605412595037363416921250632224418096991499646973723028646352441981132333726027568137832887675596320256448005836955700975207621545278030225566702953869135355605595356036390442122271037485430540065288535154153147030376602627639914040425870897294956188418459331469742970853948863367517191611071880937458211034905816905870859839148631854977502063782508565234981678545900441618042844886400031511537313549270546071179906863154361077454441217020952248865650032944303431185495892122224419283673321796940970000590214687645242405712211241185911791402768279679174521112044183605838969792143131023844231086278811272469988134498166689284758200752076214114957864686818352854351320592987689248213990324115963161182927325514603554416066826379805271121189545952402187314731219041245969486361055668058269566598468061002498470334466535692847468817842955995907200930186488753615696208603173884315972040707300423169191664562542036511689196804953842059060610845540438821547450751098111906266913200561024159167749491319053302406310454711616283150173515733482367586803417827114113165855679495040825783698538857599430957340026776470319328832610685852276056835620472607836391009849240070609190718194828954994152133580894751184550020222973749810683614104951974042196010138657920280928997508794042694328838141543409408454444748967048095171797354731196581179606442973396846922348094018831588713268983932568638775384410223918965715608333912107667497066363340525444393784616176823148581756616981372088503543485009600579645)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [422945697007496941554919164178573327675216454073167090641649020438,30830530399284500495442688662482455,10385792183277394244725372342644292,2297896008576269410524477959750,205376111180572908448973145806877765216,3464771149885414945217897792950872700477761238548054823050707764981380,46051916347565163253017685727805364850034588242158487754180129387761675918,232516855888783927142195353353040274737674813982193021779603919055785804213988,422945094405805175509917281231203686544457125899971389153596583654,3464731658781135712546623407398248950415261804093849035204794143485673,3763492480381408793662777601771,25151356591633120091309050243624685,51628623005672621085128504606419376517348705323893424747982574,51628377713585842445412497118876088134109967426213125720649455,77103986350752824675209187641657503475,2268180606174307294660212993791,51628377713585842445412497118876088120802928829170638337617667,85080734083962077393206224299293126408,28383135668628398181085115337809122840254558882655475872459173728770862862,28383324380025134404295288251845799524984326725396408053062362541902278422,2466209908539145156716038893337,3464767863898741826864186660786562020586863033753153301689006610984754,10304702158946406833266715662987061,232513542632648420299013190168363403282232201013918156118238257513676143374149,51628377773451141985960625335651657408721594821938824969727914,28383337868228401173287605012381583439296133012739382691242891799019401131,28383000809649465368531883565474048252225610475331806166723070255092772780,51628377713585842445412497118957267291335071342734539865665453,10385792145795233600474428411097006,2179007819572186580172700561327,15603934672377980341152856124505281664195790051419704633286278758337265680638234865587,310731423965091317998464948,769322779200710956488963933653818936841641834176753589,167502525418376822147102688461461041078,304684285785505571028774839,422939670499432397264301425367984760383259460048819722137611186104,6302376025793518771756867151886651352164390428868970196921,1904776274742081226139720423802490145602757369644021909047288546298900491210600392,18824146190955681938067248637063117,3464769505988678496462286830545937402460858840303843901595889463209938,422945897874752473928703606923835032886842237629204559143086862325,8578317126089510929658118595178406717973143641520256794870157549250350786604390457468950632247295]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 167097935053298355780187541527710530774212260116395275953057270095397502173138827988625215935761305333070815049998402359062805753504251436676132891641357406515578784577457313589329533799012217841487717104157842173214383385299229603293229320969060410732525061230692488987815091445757247310680793115548716031170529453062023301291007466494079037587935036281232433822848951005417794362369635841740966608999453400156587234963856549276236308096342047945229287326372420792084437100992776420789329963468077888168435693960058476022268022645297746202504822871061146664733858157638100913581466615180024444487735460759424783669874190639602035410016191025862342814567870685096803472573089149423934760469505909811363734776541272037881589226829951555986915223411617830923049786229424750093902234480283849059332834463365964989444481569479070279860066090815620847420195953941994796493183354140681576603636360211359400728397101370686196390652691362490728913796033139383149348463002422710169823110519610540769353519666684635094732234504836163722553109999577803145395688107358953912210598905935380475896068556955147354441922619062173501347243172038580091281253764547475042296623329485057339146709725447367616696016032322843913541505939487001999176051730240649902169870300185457113879208962194985093769467377775661106183848821328369229773052642559457424117183500473764047555885726713166566202374178678981590494003483202915397611152772742046233369643404961278351115999294476921383003514743467335406951229788191919078078588569114717470904306627306492850218003156570648624782290738238095670949775011109001720586071436159903035215748154818910845499187837414714870826446013472101912427111246983698824691149979927351007084022904095977635274127309816399092748789420909342255400299478859010028812054969778511881446143432307500040820194637875147318098951158572389304218339511204021752199342590393605038804134344898781665624860984471295430616680214457389699145260383066090127477725392931612211393520849071055096818435945807188594652873845068920611102312854846851657217613380851812438716382472593845523863461825491352878764207532561450214657179756393391171893884568662676321099429541596561004958596839570652693958910105145874179307876047869290636503053177201312572747041789296767255563982486119653446645344468962858444966155123426311920421819502319325580039086300851028809289519232559317552441316496327477304251869996486898884009513784548076965983964041482568337898134469081081476252540208725955481146674355439346955618117796449714432845845655325462403831193493203110899014693058386745215448014983984877796236770804430099572950172217501174936225593934746173848189229684720435952335014615946876461378211349311866565471534737689316691833844945341455123882784977773833850847341403582773037620494787821260141734794122546501166344048838993773159746457216721810417848619473512282158342583303994732335129565511973237645200642505927994065664254450329106298739814530113852619355678663377133)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [127825671869993818502441496684255942520377134148605221252560466087370510203164370867630085,6302385000508315472732538088021204365593608031134148735029,232513542632648420299013190168363403282232200608111458154070142207158190387254,422945496140301274480809101256639218761728988825013076101707345975,295012731618624760841416762,180784175798904427588505267738562015291,51629064364378158789959750816412393044581709008530882331357244,6302382007352962219043361606874664540219552016245982507261,17850659869129711178021373298782462,28383351372886714520919806308322157551426760974328914344934908078865723653,100622612332069116347974642461662544240157536147959210813419262245416925421570483941908879491115561228,422943688629288529507556914828376539052849455128958986800946655503,24989077542822864854470062235627792,2416744297862550051749718405395,3763492480380958378719895531796,3763492480381246622294750408982,430395450176852902573912345,15603934648857380566986419619877645621105408208383601683355628824486847491771817013533,28383351361365771869233185461832492409785330611286759505938130735484809502,24988770498633535441572496197595424,422939670401352682648884538433050550645639672297148360723822719309,51629064364378158789959750816412383101166842678214717808587096,17282603823243938782465081954054497,51628377713585842445412497118876098037630281709264122349367669,422939670720111755148989442749657971725182764831027511884638335435,422939670229695221312819176398497933848700617763939245848110838264,232516745460842378493174754396946567666152013830384432668722010066210658234877,1904777181465909250831639395496359547227420838627872853853466521486698484499493375]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1368136066895813151658819056168711698052080186098653320046677537759117100552213655258264552837720015052470988275219392257911552767770935720989849756942231964002016832257874091767304214214470368332703307817179788471890953449782017398786228876586336101956959449851619557956210754416973821000421495943316456800183146924064282075643947120421559894928148308709848980538394777750956108568681952807839842889740264518304920575079660073450993763397068751305564585786729289512073636634073988722766867318730849776343946782171146938315211634673352276393628275497233371120499634897582983214602976074463940830843824505272760266811352438638732339696144725935280280471453358222518363472985172069156245128589252746166100266089953308474316067802224393111367543415530367585404849664349897327366714793401088860567644768298630971679230497715696193020078210453354632212846651784036946749342994025301830603416829218803826398068905741110144901373645039057404663174788693100626527090279450256726239526646173602125372997769524310169343879469931403498881076212188351467405486454816006239037809241701329545416631809483344176118917761385414790650484124448897598288222948845187205310699881054210037608401446904977008348465676637195398483372242679145255865183552064626862185564896853172319379940370374223149857359199448160479752437226616227403645697856641109184535810774829105537275370304431288020779490961231407512928567047267348048533937929159844017678481744681263256557355858775101953163649829835346306888669489365583922548086869086571426800611351960697898227195276667826110142488509743417655900259819738151812323503735466886076730803203291262495165698767377802108951761258647958814801061959352317153089389006452565224915372856903052653359491167296685887614218995690990537457404421665906382513125570054883120328641999519122436339303259047719065155591340462981914602726640910563275901237435980561758189838769236504938581534102094989436536586700748318174266497509235998092360025770885223504593977181288936471718095851524622985051472231142207548581796260374058364361973058934691678702026063630321085648354211436612824713762951246838975387080561488354784280015988763361387234234360598715659590962334932228440546984939655091468257409560088089153580065220206272832303446047773834662902789464225200727354662984323311339701936262953735036197988427614433325105297452744691635468302336399994854723221272065348623273911787029314903904257520109131992268260700805939075901396391206919361013021528116143902624924317451923553729031265636618916907194091026159427190700685769742700926787731587645792728747405353331295365140763676439524819001454981559508803818165675644298167921661205825306018508751286096153249056629699864373357749225169517291732036286001513001368820246981878045674368409681442637795239998612328001311439893155364404257540299064477498953532151824949586341144733268005626225416392093191818116358903591078013)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51628377713585842445412497118876018809467767444926528805417489,6302292201365459282887267714706519875761002072272662704695,53514882658162319843670174378115056843757317848375406198716454196763092149580846393599024917919658917641484120635,422939670229695221312819176397830398866835204265718309660872946282,3464761276858536914586827179180395449827188320969469807498034416989124,295011698492808666714125253,1911606726310358863198767035334,3070237586602510439711037305800,6302292201365459282887267714706506568870123099763397047241,51628966284663543373072815882202645476543387800443583923696586,51628475886090466288638141211153957369140230605238415154688971,6302292201365459282887267714706506575068229108529806390220,51628377770457986632706936159170461300514746331628962405364685,51629113404246428964983335125988412741775258007219074478912462,6302292201365459282887268120473594091546153790767723983823,51628377713585842445412500442919682761669462702274149375488976,51628377713585842445412497118876008892640414564833044793406417,51628377713585842445412503765989672246937590097725924546917330,51628377713585842445412497118875840532801270021282602836833235,3464721783142272225187568194325377547180565956580881204915428461392852,28383000842560761841100819292870590653379567107113207435894875967834043349,28383000809649465417577731203553893888635545551373377511170862112629339094,6302292201365459282887267714706521084686821678104401884119,6302376021042255711665008644581589732404761240376395641816,3464764571885585268666968543496357122976899531783714897461857987015641,51628377803392927368063439682658871062762124882565417571464154,422939670720135702584290946607756973585526143248643185942946132955,1911606726310358863195545318364,1904776274189523598083310841389428488043525449456285551243424588786627816725459966,6302367041576195950597479201141977523561888474326851597311]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2910120003814310239744419569675113979948996209615608861230407046817131709556254349953435499397152736423552936692030280466286191091301343740812462892501442466475427766838501213683777676544239441045831501399184970368529969645193622544407779085346588855883230415531117661610983495791259670455646329664931247226528698846702139593975127906609669594456035852599728215806065575098943624380597198175610943620629845030748365029132773328133035499690803320725617478690962569011788611408596396930560014986398513652215468163824237564614544524680175205998148431469896345082251231773409706358506318089069392780617779450957097843971847708908053033114580974433148035517449411008593997010037597604803269578950188359650697873865663018238980923743670688104826070270228416333494020256462050903803277318267624962551270012211781584612772167237696624680612668927805841041372034728073243545494630101002472008504410210138439074362910721227853074689023973358409268695408522600631786413391935050760522651766068951466086340329536522522401895261153393899555825946059612381349033182618281416968557548127419440122953059031497327685410383219327397615471284148490656433866111975843143363322822889938696323877674490827774839553711707692254680369569527107061022051886841302780864635678024604150055037871819401113466570033127093698424973914919637700182759306591413979924901759494781043522971761879815692799625657833103668663434834186131785933059375766496096875727526015599615414732805263511016751098132054026320899167352968855641183433902448106800348526940547514598467957535424998522596230846854876287577429947508793480787794045964248533752414270849113501039129332942727020631220620619458713604830951127222852464539532154002108324725538886502025918493270012799815978003177010348721490573919594942672420788265035343323796959925874256194157909342273014409181367765510110805627613655216181305238230652171773466064898034961613125986676023005882719438507232562428081051282371346583479276575987882544478954546734402536128810041621214564638338225139580686498645702536063005637229281186937840677346601735668819723861332573854948699213119628354108138211241121718697988731184043834781277339984405323910063471605905152161341522199623836269649532666001218168693687143735225212661961578269797130840549610587515715391794922516787717336733473934792974458043194930250172754170291243456934952028654429797791931859768053800939494225582609801652913005892808193509291014622656122823069602613892055128713655135537265272450159059350830491534200094933240551262117264206622409428553664894514906127391153409779254673959421937986651246959253686647983510079337202810191444702740750177757378245681116094304730703060775092443102775406037366551591805701366804393519544071495572456440609192156877732697836644475843324367098406283663559188232790780791679574532963691381167050220140263911150790991608182993080602564117876886447485108641844513345793282081819944)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51629088899283917207837889603510015661979800754128059752526929,33798380764743577285952,459410260233473153438725442,3464721778521663252994614693051029286622717143586857114375259624879428,4129922732009502920716380976454,51629015363443198069788788241150648398934337172822417355486536,3464721782539155498181252355086742023117622937878111382773431700567369,6302373027886902457975832163435052331376679250196438463820,51628941785698303896952387183476008860828816371155869935875405,6302292201365637716072775433907418855366540359971040933198,6302379014197608965354185125728127137271927760896134493519,6302367041576195950597479201141977525481430739496742434128,422942684268475961148975300779877820059637139292551407340149290321,28383351376178125124868010291086088386486718582493234655366418065542886738,310731128745075742011340115,28383000809649465368531883565474031916012893033600629342387437870192538967,51628377713585842445412497118875701823064676101829175694079320,51628377713585842445412497118875840532796547672814131701101913,51628377713585842445412497118875701813392974252876376335693147,51628377713585842445412497118875840532801565907778121078420828,31585856004692141554554437440472719491725338344178905292602466102761960797,51628377713585842445412497118875701810974237169931577780057438,51628377713585842445412497118875701864167858676690803820639583,51628377713585842445412497118875701864167858676690803820901728,51628377713585842445412497118875701864174057611390492190455137,5149772753096001896002712700797147289631607602174838046431118085076325,510158041147287458910485859089897532385180913713454904661810918758,34236126601859718048929383691587097274773351165305894281363485840561190247,232513542632648420299013190168363358658960408994005025339601521969330891535720,628634369274414293945643640234026768743937902237178667988709291369,28383000809649465368531883565474048249566505238619069552611648785118705002,232513542632648420299013190168363358658958413853748916880007703167546493023595,3666975686402716707296026871011067601364322904564092546487554624861548,28383000809649465368531883565474048249566505238610606776618354810486044013,232513542632648420299013190168363403260448809941211756799714536581215948682606,1904750941246655859089516053859232999509613003204050712028133119941916322645947760,232513542632648420299013190168363403293115918139118089145592890907947178964337,422939670229695221312819176397830885644710421718304272716845856114,232513542632648420299013190168363403260450806055181932993510796167878577632629,280462349122434810256829511201481500825937310373198217918131296687284284077430,30923288355400247430960700877694125048290275499550387485294507281703810423,34236126601859718048929383691587097270785017635765503001784909192892102010,103904756661546212274894817846477014459755335944393223926319043026048172738038997290823615184196875647,232516745460888453826105886993969166593334200859736351083027338692226817471873,3464741533013805802547556896528585267536640327039848914204897702065538,5567651926436836812820051434645951563855741627462288763673738705384837,246086572630106564740456875027027278154748609518537152934076341736322317727110,33352703069470525884137734941215638007554120315269158252869204094027871623,3464721778521663258981656641058824937577581241644362481893065975149961,42076510451813798511455266351133798189422911852326766946848350037255402890,3464754695844938206440250297730479912516737641159031088420849221645712,3464721778521663258981656462680091920455680756346443660971631091037588,5675491713105439371998719494994030087767472497287475997166994939753878,2505892899453709330478989129111,28383324380025134404295288251845799524984326646153730607020744588636992924,3464761276858071017981644863163007923449318908513305014724787617150367,3464767858876300302805813483012507587074835390021418926455574557373857,232513542632648420299013190168362734156414452948961031181407589420786891503010,37192671561572675007907,15603719710692604797661315513214836733444518984865056966222234172067098178521110459815,28558900489821458279985487272228264,310731275886614595859658153,127827371935011449479058912631859075545378917515089947729576529553113125451749248536982964,264782796933714012697179573,188998433555429616623842915611305134074906781777359170411004760670752154649942347209782710,1904777179367778361406906245070233855664345369134251537028320038558206422613767614,345601252444217380435268587768994562096893999755679878468257523078030440019393,25256600349875724577812094304759605016792947631555762137882016207499274232296934356420,8578235629232040846721030068940182987791806315307208504825472587872910901943734747938768646878672,15603719710692604797661315513214836731982838925203784322238629229904195391645075420629,127827250592345192983728733577135177757340272745726016897747958349629435965669305503462877,42076510451813798511455266351133798189421775760065004882965900503475074526,25560142364285994745143260227700779848513853022470416593885235379661705113798821623269,11676233511741069619892945081493951685724393252733387798560265577795578039036611453845178983998660126501659191164199462641049197947401727]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 517680668263152546581210619485627216548284895908898698630262544170905242604907952407865841777903379349080828853761706074187081341018111478354974492613315976235704893904177115475929719362857085362531189660665795568190764218188211798843412936756848923471765064751903487042511172031644324459315921103447996938205199424911078284466130518045116888834973405564880020182943613358579331906215605048024108109014184877924148493210602831164947170320834170562562521964835178266514289224443797623320862653666549589477397831864312085341095289326592174782901710522217446911970333794503955091529234511985738413243835476584639893851040909092880712681561706700189450134105365493295489891987710552358783555957089558000930158148386749153737741379102206396697640170110180929744367524064135046900003539787501082071746627790555125070274149174811602721978425270290218181450241926626065328782872670777332101598876949995582850221908350471779980692683818322928633541422758339539192987256856966698343256251165402719383200579373521089264595050999499737784619777131230792196241760646262711767366074014234717815244141328717992997397237603965530553814862905938541817993542690974124859013885177993625044703472575225561007900390214181563755991534316317301774498948227313286529559377737618473836609150145099538102451126139681349828093270414998077522421177002614076322851183095112141253683211655898835995658919985410374458978018321530799180151426088924762193831203435041554512723016865029837673957330993533620343639958209977775094049896497346270002991493587364075437456699725523280369065038266624379982181296043691972871050674910165803444722085011915845224810822854026164078991987577845318132500444527102832002182187471629409387188859675092098171577140064751113257310888051559604984100274160349205871596422228995807029578995061055375377944538906957856098776537555346251821176435001473742890214516223574431065084301820212133284811441666029689267686200780502426996799030867837685193594310726464956507257632953851130780081674844732404917494217579620884571712458082116899049002506897225388633359951783783387072090014131043222393113370713496239703439919523555172713927973911751352933723747883589706666404593682456716487140580191129916561487562029974637866669719959112831920711100750636351745723352298148951257523270082322858483890817439768567665008554648800607703059412751129918167405122958007205856222921576787829204310763879149902587265544799640431328213297939683340295794383727710255803839126988980832495689087620637045518932272306972725646552084039050710773501806405690290302952185962715912845057583598320703445775802351791862645111476933556276478840520979830415606616115455700524866868954742187311668847519510813109204888951125376606792444217918678309044630004774102737336966462229211557288631800991736278549941816612826949461253805252223008269879814375575524278759968051602453636399594545693018052706613076362624861341198697543156050293621125765863226049540113769538866111432169086488902618519392341417658398080210828365016570126575105147548999938459560845772509549609031449641892822767264367972493871450991970739218583095454089187309428443750162)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769322778486994541368074672205386022169511876554405789,51629088884306812644181484549964817502487003137219979824609259,422939670229695221312819203628398285008387283298536552800814643181,1047162329793498414880783454293593277396169799772052705943741899561458964448506846171576416255]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 19051480478136365659792639400553818990365110638839765293725073716655875122687351070762852710689449094392317636226786225815801016299456869557945649683037986901277711598051220480182353013630726285449407286298207009446417587350740430971147364270508801347176241927077453663378253261804047776555882262310273746306730487237477386123613456425474194893167633007219375241174528665338302268043493837862401912936155816496853371584377478248062878168068582771113752336764017030564074591003461795910308077767045161495439616337995877544510054255281966833006871662522718893168300194083321751136985831944913229663370195811293422306887499279555903012818375199967538777244799324053867424129249707972382437696421322632966875386226129330402928654084960626894546111739312321670851396571731831341313270695124993015238248786603992870213344001859724459450935763349106203126914281529838623739013778441191683701258105195074612594469481598141031744251667304054183284276778343006413024892700026090768154137170814055416286206080555587284666660181730518903916848691007167702300612208775569515117596688342097576109803225243855771155024212576740222936852033471640575697646437105907360049299731392294019976992009222384032919609611733423878654694428292145256911173908721200168191156530260228424374776728376212551737047274324312467660640930631103246746186752115428737186393680579579974375896019383871804627384425314147439801094316941656134636797785631350068270708939867495186919559293149929021027884490612248044362035034124454626820926059645823580922352939611454537621278784935357842550104417733266892532331865962581880958154067068594190889064272382322909605098438190548825806623075607712488649927787703331127638540990682239359969409971016351188381380586086191451242070533394501380333197271673136044810553669831536869205487281722987928209221779359603353753705177424275003669068492088063818759288601622245221986285288156490473985093333184477990864937802286610940093415991763929730360897296636294379890555185636987095665967735961412839922896576071198870960586760140103737267201647090491096618528945974317189014585547464150819153160062408471750781344924362373121828622537464500303302965204749663399650925595339752911222149788787801939290415409615270552260701905059833625923541616020298986319516635849631764723809373803474226460528549307526843439810852208259597166917788113148964993772763860944922528589688782725335243697412361631886123328076320173184271736297825555376061327489616328767820489193610572668585062506738376161757828280660110862610791779211192660092732989814762553780720023651440024763144718985648438215459898717525359518190028397785766961698806934220736288017603313973959661060009391395807209694122968063866864420072790112962954911689416305071820815793451978195915447823794677214380700601789)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93911471983275700850595052759446301590240076511412]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 181 s20 14336 (Replay.Compact.unpack 181 14336 132915392328643812810241892615505451564980036064150327585268484625107402327690290540159010827027120287327894742465514683857407646539165757744514189037617930252830248561872204379073014227600053236770226065442437139909709262593882488766097589085892428978077392074613180428600680883270654620662039299047023509428013235006489511389156478856187680519058338421311678579936988979254474509111877969420761177516745802936721696061524224244984119190587995923554127499166894146355489255774399278101321677243596221872572261885306994802443632964162533882397880498917187582257094309335515078555515051894425922364795798412208888786472341486091852937295105111834880198908782827769182688839636515927042570669464593652827947578526964563962763095018285944365929858337964626435015563826088224665425248625336948045897373480340967579656128013247787150617404829313552286598162282655237835417187430613106342180732930859422959528176404157899090237223720350709233828938864478473534837511377183368031275252459126655944)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337527050635938222881557481506375600408479563451234878608113664 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14516
  rw [show get s21 14516 = 231584178501592337527050635938222881557481506375600408479563451234878608113664 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have bit11 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337527050635938222881557481506375600408479563451234878608113664 : Nat).testBit i → i=40 ∨ i=45 ∨ i=53 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337527050635938222881557481506375600408479563451234878608113664 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337527050635938222881557481506375600408479563451234878608113664 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337527050635938222881557481506375600408479563451234878608113664 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
