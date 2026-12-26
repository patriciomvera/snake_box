import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033669476355) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 7379382255801213173892) (leaf 1138699))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112711552966797))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243)))) (.fork (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 45631141994499))) (.fork (.fork (leaf 83023128322179) (leaf 85222285795459)) (.fork (leaf 98416425328771) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 46732801122323) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 117108525670547)))) (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1269787)) (.fork (leaf 32437673615379) (leaf 50031738740763))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50031738707987) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (leaf 120407194837147) (.fork (leaf 120407194820755) (leaf 8043618172539877081226)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236565) (leaf 51129237069845))) (.fork (.fork (leaf 103914386186381) (leaf 103914654638229)) (.fork (leaf 103914386137229) (leaf 121508719730829))))) (.fork (.fork (.fork (leaf 8117288054694580748428) (.fork (leaf 1302559) (leaf 52229017165851))) (.fork (leaf 86441664369572614550798358) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 53330676293649) (leaf 87046200935750735069642768))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 123705863954577))) (.fork (leaf 123705863938193) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (leaf 87650737709102135901454371) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (leaf 55528894275619) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 95119098552483) (.fork (leaf 125905424130211) (leaf 125905692565667))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))) (.fork (.fork (leaf 1368103) (.fork (leaf 88859811120682653817520134) (leaf 96218610196643))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875364007) (leaf 101716168335525))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128105521160359)))) (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747488291))))) (.fork (.fork (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (leaf 129204361732267) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 130304812884139) (leaf 130304812884133))) (.fork (.fork (leaf 130304812884109) (leaf 8707655931444491223180)) (.fork (leaf 1433647) (leaf 61026184060971))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431))) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 91882494582086001678942224) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030833297))) (.fork (.fork (leaf 132503030800529) (leaf 63225878454323)) (.fork (leaf 63225475784723) (leaf 133602945163427))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 105015777091751))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))) (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (leaf 66524816023605) (.fork (leaf 136901614297257) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178115550791936065562) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 68723839311931)) (.fork (leaf 68723570860085) (leaf 68723839311925))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139100905906333) (.fork (leaf 9298023808194401697964) (leaf 1564735))) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (leaf 9371810785588751483038) (.fork (leaf 35738356162593) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5302198343) (leaf 4899528711))))) (.fork (.fork (.fork (leaf 6912925767) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (leaf 15503909063) (.fork (leaf 69521130762156212991049862) (leaf 48933166964805)))) (.fork (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311039013063) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13758980235) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 44535388921925) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 130305886871749)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 62127843418129))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8265082710607389065360) (.fork (leaf 63227757764691) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134704738771141)))) (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232641470535) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526963769431) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 136904298930391) (.fork (leaf 136903762026697) (leaf 136904298930377)))) (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890977949)) (.fork (leaf 123709890863261) (leaf 9298167940976811344076))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612319))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332689952801)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 123710025113761) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63229100073059)))) (.fork (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 57731139264549))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 59930430971941) (leaf 57731139018789))) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596)))) (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 65428391780423))))) (.fork (.fork (.fork (leaf 108203214782563847118798886) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 109412288176133265261609002)))) (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 68727060930661) (leaf 68727060930637))) (.fork (leaf 68726792429645) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 62129856929839))) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735787) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 131407411994799) (leaf 140203773485231))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913457)))) (.fork (.fork (leaf 70926084202545) (.fork (leaf 62129856716849) (leaf 62129722695761))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107217) (leaf 132507057856721))) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 136905641320677))) (.fork (leaf 136905641320661) (.fork (leaf 134706483732693) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 66528440295513))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))))) (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 68727732019293))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089857))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 3162371))) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3547567) (leaf 3326223))) (.fork (leaf 3178773) (.fork (leaf 3195157) (leaf 3326229)))) (.fork (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3359007) (leaf 3178785)) (.fork (leaf 3359011) (leaf 3178789))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227941) (.fork (leaf 3326247) (leaf 3326251))) (.fork (leaf 3359023) (.fork (leaf 3457327) (leaf 3309873)))) (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))) (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3506497)))) (.fork (.fork (leaf 3522881) (.fork (leaf 3178821) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (leaf 3424597) (.fork (leaf 3178841) (leaf 3211609))) (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3244381) (leaf 3277149))))) (.fork (.fork (.fork (leaf 3342685) (.fork (leaf 3211615) (leaf 3244383))) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3424613) (leaf 3359079))) (.fork (.fork (leaf 3178857) (leaf 3228009)) (.fork (leaf 3309929) (leaf 3457387))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244397) (.fork (leaf 3260781) (leaf 3309933))) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3424627)) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (leaf 3441023) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063))) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 647175))) (.fork (.fork (leaf 1105999) (leaf 14227767303)) (.fork (leaf 15033171975) (leaf 15301640199))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912539772)))) (.fork (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283))))) (.fork (.fork (.fork (leaf 10604339230) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12482723851) (leaf 12483387450)))) (.fork (.fork (leaf 1138767) (.fork (leaf 14227767307) (leaf 15033171979))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 95667175669776)))) (.fork (.fork (leaf 102264245534736) (.fork (leaf 105562780467216) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 139647641436176) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 102264782405656))) (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 102265185058846))) (.fork (leaf 10603847710) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 95669054717996))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 131952938975276) (leaf 139649520484396))))) (.fork (.fork (.fork (leaf 102266258800686) (.fork (leaf 105564793733166) (leaf 11677589550))) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 12482895930))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 139650862661696) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 15301640271) (leaf 16107044943)) (.fork (leaf 16643981391) (leaf 17046683727))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 0 [4, 8] (by decide)),⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 12 0 [8, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.sepC 18 (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [30, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 42 0 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.upC 47 0 [43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 53] (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)),⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 9 1 (by decide)),(m.bitC 9 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 17 2 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 23 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 2 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 5 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 50 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 2 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 53 2 (by decide)),⟨(m.bitC 53 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395474432,5100638209,9395605506,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151742536912910,362875617185807,433244361363472,50583172648978,59379265671187,182524567982100,332092513292309,340889143185430,393665701318679,85771840229400,94567933251609,21208797210,19596021787,27651706908,57720213534,62015639583,195732667797537,195734815412258,230919187501091,459649822396453,477242008440870,512426380529703,442056560644136,477244156055593,459649820430378,512430675628075,477242006474796,512426378563629,28725579822,398961164933269543421546544,55033827377,63086891058,34536232497912903700532,178141555494965,239718501879862,459650896138295,486040249208888,521224621297721,521223547293754,521227842523195,521223545458748,25503961150,29798928448,21206896706,208931102888003,208930565886020,477245766996037,490440443531334,477245765029959,490439904563272,208932176760905,204533591281738,208931637792843,490441517404236,490440978436173,244119770468430,261713567125583,525629111111760,543221297156177,512434432610386,525628572143699,244120844341332,239722258862165,525630184984662,521231599505495,525629646016600,31947657305,33021399130,31409672283,33021464669,31947067486,31946543199,31945494624,33019236449,26576785506,3664450022650534889795930886243,66311589988,67385331813,65774129254,65773604967,65772556392,67385397353,66311000170,66310475883,67384741997,67384217710,67383169135,60941766768,60940718193,56645750898,302267762492004626020765811,274910391472244,266113224183925,266113222611063,274909317206136,274909316681849,274909315633274,257312835670139,257312834621564,547622564827261,547622564302974,538822176313471,279308438048896,266113761120385,266113760596098,279307900653699,279307900129412,560817778692229,547623101763718,547623101239431,547623100190856,560817241297033,560817239724171,543220758712460,543216463745165,279309511921806,274910927491215,274910926442640,279308972953745,270508584964242,560818315169939,560818314645652,3723878398533908715133967536278,290175846307156131593326744,2416744296976998188237481873562,295012731564574974149791900,25962752021863400147132925538177181,27451673835331179581600,23909610725211147210915,4026765477,10469216422,36780085416,38390698154,40538181804,44833149102,4026896560,7248122034,11543089332,37853958326,38390829240,41612054714,45907022012,129756600832189,116561923379390,402469311058111,402469310533824,391704363136410020340699329,31289353326164871090370,33650536567599693697219,394124871286943072905269444,33945864629959086248133,191337842970822,186939257491655,472847183614152,468448598134985,481643813507274,235322603573451,222127925072076,508035851194573,516831944216782,503637265715407,25962752079897299832976133247766737,2476167837747515523381427867860,110874169557,86178107606,37635807919851809476824,111947714777,111947911388,110876397789,295010370093067964573847774,473913975381508598435877089,494455678061052546466844899,2525699944067294602927847411941,2535592586705838546639310328045,295012731600610359648588015,2060145022143449308805405741296,117296390357397353511685126152612004619517305622769,2436553755900015486631912182002,113021456627,116243075316,301056917940763964056211702,2416744296976998214624686018808,291385511383846930658562300,461828554846805749273661696,85080409585223917500413821525277937921,85080896343200216257398988732896514312,30830500685095895032031022117589259,2416750342639168027681126224140,102286266637,113023684878,297423793991242605182685457,2476152119350389037211321176338,28042366043830084112660,102284431637,3773395991840173693419877044502,696981374102783336584288512231770890440983,696979375635865440794415236090395668844826,3773388737842498116878146539803,478750269027835068952154396,484784271504135513069195550,696981373615926277934134157719443315626271,2535609512110016986025940717859,2525627403204806843238224007462,162185370026511246986551563982979010855,113022505256,2535609513438380717716632736041,37783417958417406103851,3783299521305122794240196153644,170161387127468202615645079795671437618,470287788290532664729211188,20771653705709708188292620749050168,470277161668759962972721465,67797605706495997883648211980384342333,604411275099286884482646306721391148405054,309522645683378482124132671,309522645683402684265075008,1881890119114936044387171766593,2535602258555153365631918969154,3723877189608053071708579172676,309521760077484981921517893,102823268678,461828407236833154376339784,10304702164991478401066422056653132,3050424501049752422387882791245,37783526058004213338447,102286004561,111950074194,4129922732009881355041239863635,102284038485,3773381483992414502928971338070,2535602259293131203978389131608,4169529558678970041954773569883,114095001948,3723878399419406515654096589149,10385831768338971542009828030419295,2357267556681259363553881133408,1881880445346907620353327534433,2079960525695456527984223687011,309522645467170513758949732,297430878405763610013012325,2535592586705838537843216519527,2535609513438380695724521132393,2535609513438380711117683921258,194660228806766426906431852,3763492480381408740881655828847,302266581756288516842918256,37192960000856571285875,37488324078818037895544,309522645611314291016175993,37193104116044647141758,244588337076039802588686110225809772929,4120019211105230444888229417346,2357267557714295065874019062147,3773395991840173693417729036676,70456386216624323759461067773664432520,372358007887384040822149514,115170382220,2436495720376259463445487063437,461828554846790351815905679,59818018515166774244110451217749119379,30992789678531565930457468298039701,479948568225676996370370967,301058541254246842370396570,30506011848043778176238361639555485,479958604479581744309408159,70457359891139638563532955323616924066,110873776547,30830520495764186410572067213316517,3773381483992360453135567294886,696982703574227489305465605738508566008231,308312981777792938081489320,461828407164757958756635053,114097164718,37635771961429442105776,253228318989209752806616308309103350199,691534197451419366315262964140858274222522,116242878907,309522055369566930322854332,3763492480676610742045980365245,3773388737842498116878146015678,85080734083956028483959120700346536384,3109852876785534289533021262274,301050571432061101766021571,253892933046530587658666959617190629828,102821302725,696982703330828645146361929322973008728521,213351479155282403686396023352931914194,3763492480381300654491941310932,30506011840789780536712618435154389,3179184782133911252293593731542,162184964378319173067663356096038965719,3763492480381408776077034000856,3109852885197285618142229107161,67798417171261757632956485501488140765,3050424501787622185336264856030,110873252319,253900692985116129179111905,241814238730091270764696034,2535602258997712979467032629731,461828554846790343225610724,2357267557714277040480393302501,2436488466673677744486849548774,372366714822651027402133991,5397335743342004957008384139956039195459457512,67797605706496000835523644320311874028,34831632655246777520622,3050424501049698372594478256624,696981374102783355927101626065837685215730,83086648750900355681845256572353122804,19229903307243438914797794228834805,287123632921345234632269049637967237624,2436545287220325404174139560441,489630011036498777707057659,84415795448678549124482310457865507325,3723878398533908756912188166655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 599053248263255379289220109820946318362282052704916957485435033636929907700527887006313022404198059079522613472391313895061432601020275556395733188554519891769539332873101070176499188846089826157638136742991293456891409879935646824181348127729770300402568573366572538054263144653322664763430374899548205158727844035286026785729633140674683407464624063929237584306070102594985035434270262258638773473247831113630743109303004369768647880570643335284962050538057098773432841232054508619169618759262430721076080098498699811219876030869646650586521564437690528543354901874099665810503931901865901171032933193250892451410507133641046844681569672236227854270142850050648244595097123837755716688787633204055689647698598560384321974934629626836105448380596757558201821394564575628230025409170339413706144611101807535225596230408715499721511528573882397159204399521222369420769399845208542865912850117398512163814421989825426105818281818599896790750484437811849404638679785250940550915308424153999821010396516964922613538906384858318163952491173500335439645415005407744305897175391543674443084989350067921247591191382589702783990405015025374734154608271722451953385914139643606539688785355735807282323408615646336158668143179737512195435142229265452031454096160322554054725500948715696959760211748393725107826206495349914397619046608589325957416305390328626335010325678983748852519392233280048601739033537820148238399399463698384054234880792963065241796598924874548753694490866517259302293748237432350519031298869420348615559240337453339977683134072259417391282130915459605009177419714146955676491670353088862708729504232316631948215763877846489349792306637082248224839108470111185098093822342623183226147881551374531808999567130024343768394948872164001606974125565883976210964562277623236378016341672306772954192343053022505785086442784764076364857510906734328218250201153651569359243208806408063828743101274111466499125886493682320251900704739190812820725862014935057899218549206810111067329913803526197573143707948585218214813642000097516490242519507250450884870589183369271560013939244959993934649306596541516466927232138399720388704585169781140633755583037292624499811907130164984734561329513091414626423823820388048421790467978244605990189066840161739991308870078526919700966250244783767255368610765210886955873687369484282960403442575547807024183678670098003600416243766621706590516395249677832679285996232875488021779598576290888163229139886188921164986710112389617624677650432724933362422341597882411995668481405480737081113225149989511877307742562781662009715765939531919425441035493732661257492581781204109793565619146633900538577520941087258211953785167820055546551001938143216751937903736810766959123372564490369859556176885082256456947924266714967416280063361872126903658514360156792220406093764666311427614604727070752545463145931285835168121357525089276458113241889647274663960433343838399574550874107061694184330055842852405005961861797579611253082350750029149474354309961756033590504356286705598555522282806185195287220375491816772587301571999051863128569738980154592082110390681302420676575596412067903778097341132129438815531936201585904230409964574329403312709266506296635539261814598765211327261903236159481129443974155946015357939444530484898382144895225317616949654129318776418178930265474633633499452254785406313446083159853748881869219824302798715762068920137280901818478821025900973724584291826074634873786172934765845702905173164297412277336141355372678170009746861224576046872191101854835450837863470118872598460151273180203101432233988123557666678396422810162350243144807295485350544959514870085725597343454544623441673206421345300909608493098158485745603036657535304791642327294650824805121586109666694401306264945502659058594185048218863758646740226048901941488303230544730531796013305149797002204521027199896741428931045506116540976099723088029787693296459529453000315500845653150982753263773105164125929470424805984791079238247822358819364750512952673417544762630841640175718983066897410428540071880637651903009357607146988427818805283346926533876155243924937140510473269926518160738121985502862371070520124866495075719070873944619061739692153695105287801741875946361083303208665080659970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878399124258614864468775424,9317956058027188911068416241286539404453251273538647953928,32470161148251430588938,9220223581589710578770566136371729792775702976441353769488,30992789678531565876407676504609297,84415795448678549124518348053125009939,454574999821002989960434197,379620269776376397172642326,3783299521304906568672933286423,3179184781838709303918712459801,696981374102783361978372380764608531010075,37487134778853996597789,33649779844097590301215,35420667275173707649569,36601258895891119215139,23909718829193849737765,288967363785980987213877799,4540129834176254505,32321614270791040504363,3783299521305050712447506158124,2436488466673677744489534001709,37191554706249824997935,34240472037204135481905,32026394321216353145395,37486702611429177889333,470287197922664710911758903,459410703171527897864081977,2515783127635229215280086127163,308312538371234079026451004,278084522940432890337169981,2377115705658155273125211411006,2466258271770738274801195684416,2218641246004390452402819174977,1393962083348219515827363953201408539103810,170161387157173929478096762040230875715,2387030107042054000429578850886,2466254643222373985439045128776,3763492480381408751883483222602,32174472690159508329035,34535655966782998516300,34535655962384952005197,31583672463447323906638,29517529023204852634191,36750039967126250623568,340930363327552033328271953,442483380261475680100225618,423138205676134613663027795,285340291935918021595533908,297422908529495076428681814,308303240906033340366492247,279289906697023172663087704,19554540751508868847430990568362596,1257898213499540007081870234213,1267801729533547841065361478246,3763491271455336935668464652903,3783298311641415378067088446056,30911660032861337989466484223644265,35049271596843900279592537636475498,493256788495342665231176299,493257378863210619048628844,4090272371908672979719595070062,4090296559280619463344416559728,4090301396164705704361229619826,4209143638755366494641562391156,113023029877,475123491568991181428036216,106578481785,106580185722,106580710011,107654582908,484794898125908214825685630,489630601404366731524510336,109799379585,109798986370,282920816586765961681179268,282920816586759363269235333,282920816586759359511138950,282920816586783553867223687,282920816586759330251248264,282920816586759361658622601,282920816586759362195493514,282920816586801146053268107,282920816586759330251117196,282920816586759345015624334,2317687329478840801289321583247,2317687329479129031669768262288,2515777080644479477952652513937,2317687329478732697304467772050,2317687329479345204455103271571,2456355958758781224755883938452,34536232493500894810773,30255578934535570723478,34682797512225863111319,4863953572553265818,25680714359858115908253,23319423014440050365088,37783417951811477476002,18661797760679285384930869226771107,1723408403101898098682501010087,285340734711818994744169129,3819512132756705964,2525695107773648276458404778673,763345239154424281661693725914047674535341554431431347,4576066273292423861,26043881732822558899625518589285047,308312981777792936201654968,34240327906621554660026,30831778316589461103425851427263165,286545674791597047582167743,249913038346299138246847887131332580032,155537688445777277235920120473191191234,460619628919076135833965251,27156778182317086839493,308313128739102031501595335,308309292086678227889590984,1328619228024931396194343736797849853891273,2238410805652363463629657445066,11151717557364347468128461730841816020007260876,2436488466673677744489534296781,2466254644403037663750494360271,411048357058066173695496913,696981374102783355927101626065837685740242,19797929666752836502499743209001685,3763492480381300689674970960598,3050424506805154587783772377815,2228558059927122110506181628634,5709682307679990462751960078178052320597381853,309520579431788082558931678,2387020430027524740010880668383,279289906678997778231399137,37191933081186291552995,36306615475246240862949,3109858921414632362678089487079,26043881727984345999176293940335341,19148892559436573398894741836927726,593522905270037535316515603550956085777135,31560479239759029987970100188418801,317311739751245410837715791247498266083292263993185014,2832520458062155433599218324216,125702878592235477743127168782427186010504538362618,86969874559942316867969544847057073612057045635857,4282227697371994104678583400641466611057955607,170160494651867588470210661073063252762,11419293828651806548417124881596366611366548260,4040787420632753455921579234086,1125473186273193690495435806302118689965776031868654378,16950548240468955276584528549672769979919209262,9612937585880030404177053209725538007038655396531092525878,117291216067217618419757989511375169434893341102923,2052667653387236356515124800078343146804049,11240866077025456560894031796367935449135190866,309522645611320897482625876,19148783572349589472217744056161109,93547479465171186863634044909336018160429321425753,4327377535465225953294967098994517243075528272186284733066845000307567,2307797108824511204319336076145,1897368296785448254683987054155844824837821058088525356663382144729805922507690878,4107742508908417919,14318232778873845319928531810858422722198737795,14318091198812330281184158403589775688444154759,2436553755900015493231129432977,11419266602074200938909577917991763968499258259,69999967356442586188905346088006573184025710459394831136814697917010686904668513842084261672314999717,14318298113088294140113518549670480697812292521,7871657427312467426329443952819175032499585038928299889578,290413121552115513954564098360169732349204570142835451945684869900432435024851,1822468997229237788991648175060,1742394604503705611720016004601350613373910,1747841780830432269511432800786844662633433,5068998227797508416401021407224583062763636282777507000037968574157806,295011108088942715088802806,86238811568986952476687243922602974881484532093947,10616417994861286714992423054248650756907078655]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 65011844911626002771955155225760954772296351812714836839475195152720446873488107429551039557610779256433936994573185750550052384427375665896568603208259863559848522579460059683899928855706717777581524083765826463640692037721605283505829385269556154158634967847993491117182559132400821332435191528745298318057536681858922326414092950589956867676465367896351765582758954100610745721268911251608611861365045165631766304206284205987156400187418380130610653592839023795549244733523957482134039953255914544730752469801685779901045780382864127075042775133886441270046073978422505995374931593282296102908150424472345993931207303541564225999958850520136733398563088423825225062935192565124268302167684179861216910435225989936463837206122261790890255126093741844685956770528799636110704815816003740126881282771621286383816782392368249115838170512528478640076090743737088804640680156686916817910875604494380853731399781130677285348820023806637140460199124151134447920117913922017454841363123332860022540729769747305312281464921882531445308386349299830576627385704005658649526973962768289691328338629974092218583496380006471748179569135764234660604432439288850221178055485084799550366976388009060197040831469013641369254572434433925807610223735303557002841930979325292003317043082328016643475337971957186579168742430283034849035381469129879214546485667610989398359982163386648986392049986877838442336179265092754012040232478835410865211773740068051072684870170260221921109305716597096184976036259077396298691596015796166345858326518779351312624411783486340700291330939844132647222141556291221446139783778401376110250540127624835929592671565386511165809063057138205454687283664664985894146209666426342864322951016014215124585237525239724693841785208974203638723439833610827585475480991542642464929302311156680244957109480948211359427412959511640381140229420847002262857060699848996478111451242023929278850383319575615229127270650753659854037943220785791080117512487356793764182482243702519111087522017112905622684886483913002596629872762830450870483934019110765270817471664268007846736216914580273049019447561120164484314954437467411516720218934563917132779139403674468263295353353045078128124734662520287691628699512823912680469596538631850071504832909380880692854665264082535474174928010921497960799949864524071625057561833069295737328127878527679673705633440208469515371414179485090686627618804016283598463764147673533432658033549397858862199626158484668097872397713446611644902375403811878995312603990998889950292842568867177990908736267513069882978184891575483771931380045572043281810361576183000280515374727984599004061419553276160248323476599065042667528633712486165019141602845136376849297841689706191338967675547308304421652803375386191826057421835339827629126880711107851049881294506529997991373151431754679570164392349836783959998212224555822820851739379267469718323146671391414464577324283989844203550782739326722231481276972240064389675070000708205060584924408244849002131009971847576655607208567201322380672095071488335413406366911933477204574032117389092299348505884120861852613948361041948928383719797015073266881880855460570428030462923843467510013598637791973075079625989781266950938091608249718120597757210222037321431033581506738283280953919003821072656152114951857147933022971266531930446140647979324641379027800361471098580527069740498029937070947193881686025142466691744644620450011570888413340380199587083899781597593129473376507766102663123733407251075547078335612879882746652930794499933021684176)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [14318319891159777080175180795941166689683477672,14318385225374225900360167534753224665297032364,14318091212104610239033317132627846294737491120,1393956766192847479056300644272276390024375,6277823172796689522793899864803910530481701827960648766648,20771544757314843635087102677095609,1747774652626075496879013650460163879736542,85080896432399607344587011642351162592,51428172654784089217494447334170112016427354089078611757503758,1393956766192847460915329800302141190706447,528258390753928002138925193936139106836716414524907385550110201140,7871663432627512506672733456959571382697618219699721442632,1897352917043656407162477831362452973624277585313314170550069171663696097882936703,528254774701864942107314836012364914766040018491782136318195930528,116925840668779913446737727902890488277306396612008,15543218847948142316647425521067223351408261584236003434843244808206756744232174360007,291381968834106118040458697,27831036385989184300303456967558872810318059837029236500495326280149636563,6277865076971679463570647755781116009470696731364263990755,4314012763722602927502636619291852478692074229749609104251188400625143,2535609509748491449034037270008,766340952135603198921078486275742342695352450968720895]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 29140059571398565056230037476155745017387876438970151637749368117520082020524162208715562997987747432455468440032974800460565076343620225402521764589665199313016707626247413411313742293346836392854663364583944916493979568925600488494564912665814745255452522687689521087191799914685128908672252746185890943038957305311992847213075294995384905545309243120500160418638485171509882108950365979524489765703492400379350037294406150317602371888783535725784125870712516848999425339584213470911826407425779295382308260708649532643679100938364643570642539434891297434726072565372348010861769666109047148074012592954784523308031786908268986377166586880045847773093660094261283842667367100575278912424128292942520233255576194377228033906569342553660368800173354778637616242053269602817055975266194202612344462146432933257318958212025856326349851004350931704732793706514780518230384401378917513562237014982437870916370956357984925205144038796273674926381902889649134230420938033432683436359979679456355771608760961979085528700461007405156880730423921366992405992903044412413056045384718513967267823931238450631976754209053744429158866086983597009382570452705800607203835687556342219874381166644091425777320134747911207852963424342037398933176044539374743913393685846057524419988116014958837158002790363590201852772994242777836996916949431325053859845741953567074329129452133515649348564571644554892396483976539250178017297027796124090379275663569288418768875476519869815280943738869954883730626374978231981915731620501591982368021285900481288471670387825280626561505362897705486078887903365800143053349913563111380626876905373841575904826018056743649694185124233089816744349696141878304523906055017661232769105009491624467017667059582510702040279065740730597641376948594315526738403006002191127319304823143562290497920814026299025471279781738498255403544019357563801254502359437452448926384900035521992691288517431462247589548097448964539299032325804364372307617437379840450793813117528035612794212183096832188914036444741019226082557718022859837609513296034766273312553006948807004224095486851076025807517191395470934939924645003936110204125468062329210740677037401404580147464238754605678187945126500127945341950889700961483037766155402001918253151579454161027937552703868181042131859044161315795172204468946680533999654144751735403192764124898617655659536737792925178949907266427745128381292176004793627932473246530487840398287166291370443983023952167821014901902536372201591897620751997836606546512467685789670407733975718340890276046377208793688092050724657229634656994256636300158253502960319743494976138909216263008261196500928510515494288512871415400111201463902312561839693696642912783845388683680107219069056101143039175165377001526395881269590252538836596070188484209171246977561660631798374583747657839785583203437229388089284799651166293177)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [766335836523033389012521076312665647776718410908178033,2436495720228595432264582239869,5397357526731373475494443725714463767805499006,295012731672674566862411391,263883642161099218228120454721857394311,2069121502376488532262019579972065099388552,11419370051901996838603929261958991795905632227,2297893588806168727225953851364,231612009524452278634737264239947968682772504226186146986448393743904275175397,309522645467177110828193767,25714074064434744569996175858661222620086630958257153841764351]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 339998849616762218450256104049049892786412949796060221851931906847181201989364610158874420293335892923222728389961119494584586738591870972960816787656257209221521710806848182792078383238957163841851727081374046573906921696190801724932067976956410050792093976611218502391191956111077105897845437196567897208150599912429713239279028795145556133936728631389148573252093770659409291640291561674137271914408173027098510722321604014558587069773945562873159006334425663741705127014324392032793620469029775872194258568608810645586317353979241812390404063991987983927372261244993709378178459813787765313892666735349442311064508637539035921310253536356258009616758880085076657270357112706017202358255635783374163190054529568786034227953385339318050804872282942532164844749756776832286790828345837450215740396300221292105326432171773806041519852654615221739760891230043357860127291783117220266807794565089122111215426083271570420346434391274011162358555579146905921378281181457280377609365147071445764591218886479675731034989956613373428635066293592440677045289561411325928648922052100045770710061210438875790642057875334337538950918603936536864971694274162342786639922509404117289412999536115874169796012574749032396906691575635693781913293705617311533432254813648597430954893543430012429205991814515033693997149053464113019190779572353698559153980051640670741655109977829213078621420703598769734660900276218712986983884357689079609476617810858682152705124533965887517862664866550529068989262524036632780095732646405510974486509730816417502969665778242894277431135899747451839548213562614461275294396980695942355173443007986871408646760012253318705896689416509198045965342163228274590819318916115963926295310749951164538781353329706509404086576749615228495156016289812552335045974172167247361068041607039328657366177894807159425854863505037746811756582486886897132510420673117726712958179354809401299597634970011613002701942090755154311300392228898899350838922717772737876548411313553147932092122543682894305588720901761016525577309593155982984398489176975702758986841786213087749328843191911632284676644927225624027585947915126803735210473802828066963677933874665408860620952698859240393216709752947530333357164327201198021329828754793471395857286422591064900988520521858715679631256626113303711696744611257763551789179248881341097953236293866215996195941181885345236212652613721410976936997089471483584265169955506102370963035566748181542695092933485061361807274123296921732484144419717229310158065289375272841838532734947427920071200624477510878972142235397497339433913633155888540936572679244137545451483447484461160851734210942769496316357377108011805526834705401632890998695987809723345892285483985810276442019673012818446288302510363701287524605182419543724934203908750486977848982865162395183370221812140029299623578112730968521525063734542892)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25714074064432917826759427939067941878675459234087262133098522,5709671415984413272346382717303504695588755504,593522905270057345984512122461195089156201,164178806342230369147424775509465897087,144902403591350106759345204836701051009,27452052210267646138499,36455018197933184129157,20771683409009863266485343301343371,298634195532300556176201876,27451889966313866500246,34831632655242214119576,5709682307679990442941285587846704831793698975,5709682307679990324041012639184874701602101420,76332696027358731559641257202510552594109107528916596548769965,383170293469302626178438982443540096855563589954902206,59818018544879753038652850269205960896,11419370051901996838595464715186368534475970791,168831266131175541692867213699493435630,3138925054501084968791606099214748248378703483055814940926,277154422952952319775224271699652516099,5492919024850668474311274609979789103777217569628726499600,2535592586705838553235574790417,1897352917044182188657887331929855900681008585502076377672070553565216751282297110,275657520292919820109486359,14814614254602298349240372929100451663691509345637014995265727183934168505556096784688,10616396190866612196169767414597510281559578933,1393965406174820013301511278492795704351032,1897352917043615962303151169226125190873565438930229663241886639726199469484284259,15543115096426050405113926287059263918060740611091846226237528710816792127817210665335,1344952781555551184056441846948881115126141,5709682307679990442941285587846704831793731966,5787388662853480552844710212607750460272978018359273331083,127329198869880589706979723685613856254442450984623969034203624897814506625753523994499480,2535592586705838546639041894810,1339506269842891821955375832548626163046811,221258367996203609252174236,5709682307679990442941285587846704831793764767,20771544757314843202653560607873440,5713828876891516474206007303748021874521020881915209521572,19148862793258991468654534812244392,83313889902058023303636270118881708166662720068011,421296978868431121449872302482613373546583385609518416004557773236,1043080797142121096334456289308435759090616364650758033648554356773610661005919741548004383172,8544917890187770287239900776991041841662072648403667103496949549863804276941543363174963669113317,718440598670787460378778805241983524611180417218714093,231610463506300774839523155339386991372421081726589405777873040246451605543409,6277823172796689544548706856110261016361975483179610151413,47811997908247223259213321121438996723144646232332534769719804,577182040173659210903685760872913377237503]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21735806686095725207463390156205957628086826194892974872645081358477013222265065089252093493660010681504139957587130585277538820326062467136892249843528216690179079120657614552451997047996339412714631241281991419481209776584619977272066761242731222851359710015472905418901341951554194003804647377145770802324510291686784654617494945850324531378015276159174978930887493867993798836770277888125366033637643374627953786255119438884478076333639177807332997084789179565670622430404884238967564872110537823533146021703384414128101313979142419459080972902740326813974956179599076301692157021535400947056923332918590029761904262228648545879135750707564703466467377887606468774401857203842535376316880347232934416478958210445752473877942832836018064376347472413150648392163664048992847535465064741037122670570210092202376677990952336864648145905124552192270442104557608869715021967371908857436923905415943889385441926100360201633555708895719329766806958746340969051727622635895233767740179709854722659065250914267357969339532064805274342091330736588313948815809373113726286422902600152675207344940039596249910314591271217088888737669259698676183420942550763678800282670890228892283225995668250031292273702937684729889186882157894514767317820590183565083506790952560181777632582954422956315417170720409931598859886503331790944839229154574585038654024317896409073136886387091765094722282303751090410241060924227010263661908909278957334767566765955123370412554036502380904566468387275362091029776198487708629378854779535722773016780572257499953660700499408970713902676314191270786428730200634178966773431816090711690976433955245711841979983600495260576472775368341285585540671377610388638329152755685197155156727610587618225581674786105336209417330156399301337291924808620953735766135332519274781487419359984819364952866597172666658854447309471439648630014457347111347726996952802676095540757838971740738232614255117463569850531695831454091672757641673917270434017749525279722733702228632519465478400539770363003294004637952909418879367622649414351885673749477402984612673000639790891216720631211257062609456884648240215029649268115231080751977296596553282029323507886736476265488249566411624575524621252456852574919494604338476001921168012931621025946559297633466626432135639316478896620470923069168722802064414235417957178547206926319774403566196184247714703136083022697521197296710547195480821692012544863813306732572519108223406370673668904249233209821083387988965474721257992379064185637120667409222278072870360452601497440099786457705732379345108456047729834487568981928886596202836460410450838858967397261021171179782335871511149992551279383434587904162523624967724629029050598534834265837428786488634036942681698381622968139454025367178373381694657038324828749570321053239517690682176583024956469076631191424472222147217789071231791009809977293992702734034781771263215648302259810329453185172065633953550498467097761014088432)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [217136452243803048172959317003938097639453224455449416597134113159162679466597,67966873868351094989359832902251782766953298336484,92813650544708227657912807838168582030918738746085,28189921929233952086770,696982703574217583366856150860193460919053,47811997917231806403371598938030545713422040591002126636751700,2357267556533577324573147831149,46773628212527706754082531005969578700744889146223,1897365582024906190339561330028121128574397065599338339191245913850575304480529342,9768276328488901184323654626763099098084154304,1742369349171785698318135612286844004998082,11240871532845173091170627036256834493549910984,93546721234395234159764949708708403136966028958680,421299791059075370389366615784782363414340168752121487368922078197,309518217906306051203832824,87698395064499218888354823139553035690231746468858,67966606259410042580123954946518196371693020912636,18986405449649236921597144693251071]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 633245634589406865191742781953482400357898545277395663335671525032447345166881657393638909716523159761228630630121197421669826508337489408198146201163357664863772589260268741851441641090785866283191196776096271247047710379551864988757738130286037000329438066635917883142437731567636117225754046502317134905496032925202924201437322763101244490159033077082054932489184872912463743809670495296579902376610165304831986543488460309944895234037292282056260411298321349335888563220339453995991951785229555114060352862467214519160702575649178077902349324108673109402745514567575165842982118381066624649388606296115778424168901666362871510647471155780522420550222848239129175296504244506737727328713792014218949989599209484807509158991725145134228430422584840028241414186995480528777218852323861327572618106192675550392842173198203758738092074446834599653445819460861259230680016328155216633031076261058321116683958929849774254379997567283187232625383374769763904852897601709402223131239446493245335464049788813306890362221036113090594493726456832131536403653429694373015956495102675619224419492670685483867290259910067028131931711442151117720128378327499790151096932041959572722314922768858498178577658598934900396402902243661555542815828584735951355179648960482746808146808848958790756817144820244308474350719304521073145562146358744015810950831266059101660762751641317812236600387742280261935574554823651835594788699833641985273773236510662133304041929052461743599732200460548409273498857815101055702045859473447449235477570722653147309746571276118365782683022863156741774637537516424698179492438300834675613526021487405379267663084173497315595664872517334529154115959325828951146158822613006621596121205136456116818569806028425520231631605487535306114116570342067248149798468639353201133918396540850582459472016161771232483107024535733926218970992196276660945924482839596470425316881177192149131587468002598463303954759093312514338674149260785646479019190734158211320693934949391462338220595628863763304557053907881361165654108011497236074588988631398108998242155208281243719539683074477521486229070183782981671532924050269750486981673480826961336167171739197505160910839648399207615383893779836022286732524145070007510582424053444827209185516988614535166506300320294811775050097956564297595648340337210737800919947942439774177320769715602102750281983435267748865067316594508775866599209079807708186720961543041654719467566463735425393285750983190287822001367378369606559527396245134112431869368729865188385323239687887572528279833635927828984923043229075283903856109307717829457157488875302748163070374861245632252319110108103254306804506060136548079933300063953804676262899078268235990332202650581268537273850439389197531249324884819563734478806598592635049793939065857022480926874880558015536968925878575446530660517643399406860583342693520807442056204188800158213080750742277124976189572200071998870199460269135683278487844)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28272950381402866044279451201165523520846252957298113645806688689441217857,3109856503562993133419739553090,2337443590648406740186889231703,1285060426603059688532028570104323189251416,85080734133492979066594167933251493217,19230042004891512724023067393400162,3050424501049752422387882270054,35421784130496021437800,301050571432054504695733612,4050661917871631396599383661934,3423140386208718192,37193104124837518548338,3763488853161210035830299434356,493260478438632557954407798,3723877189608053051911195860344,85080895838114635599865756829499792762,37634781048553328582011,3050435381382074904257051630972,3783433712218764044866279120253,1604557696849764294309094104447,2535609513438380717724418383232,2535602259293131206177143954817,309521760131583148199026051,4120019202840080170391631830404,170161387157165460798983234891956362635,2228552017807249618943145876876,2080010538117978362873132813987379904912782,2466258269556318338023122804112,35049241881443712377145271124762001,2377054044537694143155753459090,2337443590648406740186889231763,36158356792969037356437,74445774203715786664649797383481400729,33797732162838648167838,67797524626382444011397843746247810464,459410703171492704633396642,304677643480106497984961956,470294576908542163070754220,299836035676282927811665327,243021246520722781740604849,2297839182273679124903813586354,10142403264407387631154403240320438,36602663981589582618040,30698553024673011178938,138253992101395788956576036517699132859,304685909206868138118913468,37488324131611509562820,2307798318193863324650466713029,281713661888762991908494791,29518339688731844582856,1604554069186771662890964098505,291385954105702490733387212,309522645521233511772429773,459410703171527889005485520,279289021235282238562311633,4209143639198070324804252409298,3783298311641415384663353433555,4090276000014495575089557380564,155537931874327154052012806536392613333,165508034338067274143234304852609474006,29856964834787577992600495460949463,10304702164991478743359784409112024,33832327020622881016240913838644697,10385831800987052239343518724791770,84416120135610193864954839932163857883,93181791801851533230707890896156936105187093519836,14317775398827192630992840816747663542198672861,5575817938813371564616359048522071755047771614,1248192555934793988723529972610682611881254232887860703,2476152119350389041610709868000,224882635977086221438164449,2060143812922481788996877983220,691501105792861549649646144786997677367234868221320703]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6033476518494341337661569515892745845549393301738705424796282378469038236564355801887809699223565930731682458526164898826802999205474815359974429037105005828863046845130847003544036769362883691889032172160575827581432834383213774536481361788684439195802485896027037102130758076804684406619468098730443712249989766278899418446519956902440652257960701060511708287120869110321110112119960430864634684414132871217523277308894057608756130582929628085691535430393867059723535239922227008015526418864563559553091882572010808023912863845845787802123854291713328564509017525327414548638619200677842130119392606126760617667558541543533462512887375428885865486799343615068796900286861608065026440686871526642752579656538560246081355525971128825271385833637784765911806865438538659601975843634200540989046528612213641276660688678822493929643781468465205796394545693146948498391097808132405510370769014296413193385825476954991733855347530837021138287984067841902868272374768401592029784730815359215388845965488279927904085765818762299156026642107493818604956580235780917371695322048214715369097243286415575343087992923837101380700563238524035768942619041103081854890789035511826138758996432902210692030509739890373685224420024155282187474683191236179829732651215826010727479678350397143783453560066409922898806244773385338131617086111470885119721334728034052110179884672195273521603877469653641634890588897273441335418694273055928942457253519726796869789351633632743612448229460012104777213268742108975947686333996873424452367994978656756791164245762819854417163053362783725377895197751577406803831488823925654730646134016447785210018815314726869528403691679484156344476618525424593620037587786522811807724426559285427311378050782191743777645269924853343969218798824591680025336449712806119372985125055681157742466989295680091834417223616622687696725917937038838670531756948705864560945436416267287643303020406152711240989000075602294540329740304997602845602763912621938727572018492205561607242284126581534351978430196793027710635716434371693200773870177931569027600192243058325434889794993535208535044183407712054138694340495429622382138775786300176919567883512694909472744861252534516180534468169105435416226409851375766175859144255103655315344412797749487891232074932314675651316408318438168362972608699193874311150800195957502797885037745757408724055931912105830433560121949074043944774013544817130833368542867664479579821646617019622959902642988542387024767185008810504614461621478931464887871211795055527659868463757461264034053831259157423162917928380983107462024399543537863048886116497623749786848627151217828185366572748776307697729983010156548789952851431189083053536305835620795524331613864191119817488969086710302372053876275284212054199514334545862783170027168321812285223556701695993641013249355610364554033436926870983644327898750839892087134232931367663445916157710718290699267814709047270686599201414596848798209400481738720818250132524417249913822429147430817930246729497013921034833906519143566738314899844857758533529337485185943841973337090025742125849732850222601068710892249181479100958850869188747949309479545185895985)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37488324114002409987637,307104350925728376260304441,10304702164991035156725125017771578,1225138159476353398002179583785182329314875,1263261083739698764995389952987931854806589,25962752021863695295038106232692286,299849024472130763049442881,379621450422038109479050824,35421207768704862428749,274453169950472785764130384,296213834703536110908841555,307102431437614165846138454,2525695110135119790055116447321,1842265156787323341012868406874,2535609513438380704520614157915,309522645611292308568743519,3050424501787622185336264334948,299841940201639185193115238,183777976978136148749327975,183777976401605027164855912,191032712487444641208868457,1132576703294664019738875946101681127431786,309522645665377289028509292,309521760077484977357626992,2466199027616472814692344634994,165508845664166816708965183237451947636,494463942418609938515959413,279289021235262444668558967,74445774203719413442108641271005519480,2466253429278373500602956258946,85080896392756504340539633194451148431,4278471909355921905637561998993,13783254489453086831756966835369917469020561059,233954512971094263882655052930997034661,2347411190672011247670753238696,291384329783294536016404139,3723878398533872686337485446829,3783299521305122741461758975668,2436534410725430145571917635253,9219948180236331739198779374318183907072575240705706958519,11419337386788614432134642272214203039824486077,10705577402893279851315052991584733171110649534,827634513957428839140810801590023917543106,3971495407770028118708200808131,4040820060596523082821065776836,3921977816825126576430749851333,4011109499653673956223486795462,3852653174625145281036398894791,3892267255882277449833170869960,3931881326512895949911428832969,117292286519326683027854861593522304844745521962698,10225265255044533029323847391287061774595681009735915740875,55542638036513124263304640002267276818684242501324,33183527568771233703142306175196877,827637173711613482781490578229387665284814,75529815492497491332237412756221587380964411321344459045805779,3727412324946463612518649061869584782872449417952771645140,6780118067902349067301815938790423181696114390,56377825827973983313623,221259843645657536554344152,2525685431496448285460955176666,2525695102903041231291102731998,2109703727635435256167126376162,25962752096824622490822376517246693,4120019211990746222419983146726,2436557382677474330519436304103,7700179565895803602597160531975787409164541011238652616425,4040782583748739252703300099823,309522645683327902709423856,84044819431615286290853074302456284100058627710706,3549170796561997557,84415876746691316183847136778507493110,2535592584787124941610959249143,513810151120622790387408632,27156904261108635737850,365111831775401148487540476,1355810576707077668085205784431760813858574,1017728362342801188329879688634257536929384856344010513,170161873984536519601169422355555688214,308310915688428876219195159,696981374102753636903678039636835883294491,229721734285345357396647709,6780107180194861829398026561188553454751260446,159526507990542030893650707602900295456,2337439963428208024131826392866,696981374102753636903678039636835883818788,696981374102595161235836397127579852611365,37635645818847963881262,115655168576403358654615593169594359649,90986684594545522048185434326490943527151026839441,37193103907133142900644,270821817428686896685129658,1881890116605854540605524746171,3763492480381408787072150282206,1881890118967272017603240435679,28272990824622714117693746256396053726408029190057188041803310303063842784,170161387038329267855061026391565541345,1393966071681214229849913090298307238698981,2297839181240535331790813044710,85080734133499023252970383310096310253,304685907117057158766305262,28272990837787555124171365420679182436925101414184280403007470830776754160,2297839182273661106107257593841,170161873984513550158314790188755984374,710909196019090451870064087345073098855614933136668229828025786361,4313973264180231433705574089101837174794742051731080036495908718518271]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 125931687065807051402404414702045433840293103122241665607498596200813504047773236339280226605066862111260221161428931516282959497701305653703403294138083262300342163159372371448157539710176733218902176523417453855873341316851656131117405623964400265521996322148359035639666280826212628007584322611586790228403467154959976603873994544107994023820166164789522700641030557031404606795634347973790868300088953990363679565294525748388721138054846736669156283284712575473083987749116447592991337657386419290483287506533022192667920351077851595162043593356947080751503771446492493359581606613992110173245344839943806763172166398975544722141185849704942567887311001469187715067960651990597357171123014234622769206198470491805765746859178569554167823155312259822131262492701314501302923923959914261749646378254824997261341588130195227483645660958756138145997276052620705623109771310887517556149549866976060924350759843900251397872271074740013505736353935699981893186822851518393366796452969167106077724341200892747261884815141064083408792279177391109743391703587683740895870903001235153028304121766924530206771074912394701369276744078669473263149111636897597400860013169734624886223820064733332009514169867048410883072803426367662644945713016736173711765361087239769080385658112532879261398677818316945292272217370677423348769727496772717437439286468468974350949956118451643006659172288438592249716376237036642828916151671853438417950573446931063564008717960202640267311195896776622580161787476434277501191377116299666720243595079579991586156088346377344188057258147572791985324704844904322945221442247328329133678944828068159680262894218846572932081302388346121272232905230081988520177357700905383977318169391326933609685828320741377170443438154382409260382560156389304907104758281448903892785815394499779218927345427446194979239692087941429404624362995289113912905862609859938064908439895197405968003275181255272881158756253573383737756780096619758260007831862466888927970097755179029840325802244656913031993359754691891925681199449578742791006919720745700491256266189818644893961213438283640632460009945581196545996555640911120633672012621866724941727268827668514592249478355856205951040297459855177015330788858292286796936271051410347258899389081990050592899962772985880470345252007580730164785546320381066829743451427062814477167840087193720566681043147799608433456976162496043187782695751221513002884699975923927309046141627713721605010087102320546781583271035098112762599153367007903014540625080967809150298268581112899099915144666695016214002393332636849077755539042872086149236272963934748976860282099725076704985826128105028952511263259931968685926376405680371985446678251893165397347410225485688970405952708546576721683710990142750807611877470956544687986383866911027099449806272176511873164421188060097985866383761855273584904749762799255185330506829742066432527731105344020762879072883859930286474154817402445393716355326867810304537205177582611910782797075412218204117315863769692808146840893228901933115035943624747046200384753440482646759709595804486111067305379586210357530981103356414433566758198783588852780047728854064375069482974990947362135727499891112650375553763069853921388259624314744058499036510168838014901504513710226052836034869042705885259118999884428971717782893435261486759428938323491197375354143950896259536781731812423952740441682161353314230382628578)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [156867727846851209610860233000726569028,827626534370237509917171263829261282320454,90986952208937075152320577257858628443424307290215,11107023490220844523708526930670620937623969898,11062182414450314387293896742740168062765113481,455006387412025240724302792960968838851875292890472656,29858014610360514683863530969997521,10304702164991035156720726702825682,421297380602834433701608644641233274368122390075139069806576935357,3727412324946463612518649061869584782872377333970454651328,86236893438087927687873876138178650144893511147970,766340586893998336052517514724582437295457547930313162,93547434939922651456644980475047276996873314640331,51428123599959175546175228194096297537182804988140822131909076,127330170300713669071393269161079397884185436808226784297828330515783915347486220332311039]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 24513467627229351063100850179080311960196336454584322637612031700825921004102205237397941274741172371700843158477047576859635898479530790109174597033029639858381613828978205144932351487585491539789738995358557707712094485190226638820731855000897597590660544027772160368555809566405713514903553289481931797070137396823771025476815897206509628245216978803709475580501792728483077717182659630469445918606868094816998767490313432798574567132488242193259707427474034235801769979107264066434030069519022472480011928989881831643053343272419385618516766156121044465131210522340319459156356598293782856383535230096294980713132875810980106321971959251274852208708761223186723851912406099664762748640050196066548658468600395977910602318715643076918451683691164535797204910152952389772536519281498843442601730932178724565651354503448840594468975295962702600572568592583058423708590811532348484614126128979837201841638372023783705168486732261457335155794828180440381911876860663197326010201517433463554623137258589270427498683768783585433023284931598154928675023317554000424499693975416606176380192225055038832690956740785303367309057880213934365576595107192455732437917061296629622760009853376397973937582452771827230170859206934361996907491561965220240720792120237663267676477893997564586924717223767546343217891116791810926571620527162144148131565872487868595114770107970910209403816472638791391376134844459065102814210362635620139568912980143603013848211527929238685903433854528219871164334007658824174200042623693561087062578977999321589063465024680389310715096946799941447217149551557205076148390380153688906948629545275592247251294169606715753320257970471321613479064059405040598676545130166096770423076986722936603299805579974631139375925314494262995518266370819557042382155129491046793225304245469334974272546561388139775652339591306367817678657273659971677511957913230882178531376138161181241933347283150494587567309602712315367280653635314800530767320975531234238283367468440686130760483039712465743775503234647658479231636621846303922223292412945995513489015840283888877529693127344248306398735346469595140747769456193608625379947141596184735266960798233298460292899114930828357499282598304040358163398741780245849156091720713813425816028689604240542738134989164443911576127934797836507222350992776634213316011649463748629659515171682511335867651220912875662902638846075623086180957897477924032318660619565790680161847957644888654341861425585738435561525260069599460573088918821733879392930243583021819849812314933421118420523552936410572500281161998387491679081125245140013107130075560293780481360360871968643815028102922851744419497000493619474339017080898700782317339437560528918176506894828126402680682908400435971478085615405559985772078378710391148392298828920615102205833955969687867373131605652944599567318182851474851973585844736708945563708180629)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [12750557961285564363428722171051660553205865208413221163256336188732470539563532944263012579156559,31436548886215157981793,1248201325078678348306133714756721408031686142499955314,209169109764028547329696538,37783526016212301489139,51427804694204890487617830736227417747052878930190375003628532,766340952224806177056177089726011841936338658505008127]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 22519427120354213314433787543642502004378415001298434582471247175143498407905415617709309645501643326695528610004440650250503077958997549836276871058732689590207076838509760815895868602227703908161664807122420862986275055785017001162093138639938183625357966618695603223310635055818378002255202327615698085925465853484330995536501788381464453519709281560029168976954827081586102127501692024254449733442386660740146115754379402549207755853092504287219319719519382339669758076023039100058042458727689979851897467297013405623838515174899879852691092383866715394631629527077259964683277482716333540928299585928034417484416910942934331727182484913447677288261994507173507635147709801945662432036573854633097604424936928461602080187769146462912315613142657045450062216354312088834027020483477846539360686334064140134622443328949625939864855173028742311976858612606216486549633149136309065098680609477780669540739355664430407973756060714452516157771277596030595466486716621571595352637803246485536153735277022517331855034948217124527978971097678090163633954893126685362108447706586421677203241003486329573311539484146943708729241379604833057235279274943645644129382383604245341810932715899996527947567181455841769247919709085185012932112831167933721661864376772674505683907198786915475648562317325289347935704569758822107775568444333808632871460852465979173586147264468062560587724623511298091262106877458119613164432157166255081723971220797027833278426821294543376353524299652899798277478077175881114875197514022808173990950049541834580648628041494641562419978494989334063768507746126552029977831354567760327995741449551918478961894362891791333559641648591125874561019832332231400452593531234247989977281325052351559898576551772354686211160380445835803225253013576109524707869118198435873906926210606617802559050877190840726610250934744957220887112316690822964707145191719500539394964827747170540508210236170862752255258315359958717493818733587586968564217560180555381497391863006859684987182306557885597033024436368485666165946646469179108576960976792768735987158986726281143896601094084125843340143882980305373303742352132027281045469041589443041825938853744778939917873338554496346773719063983350032304924947433779877069845199125018749534210293579692842019892058962962996772737771762528366007653474313709318446573587531408346005531590276976863599920345407011690250141944073775335956607654289215247284970946479347266025191176803836120969941646842267383762188090712539190349395655443726644488970083891645225247901095044409593630540637397886933522558021883926108430621053301755516208699538426937720364410522131382716887271474891185847465991937459021105184292297275899728525345463115089433242791515661841205859025537108550453568011507841700892956603610550121605661210495090459241159888148124512665421121118715041256963705469573775833653509906165295865956106)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [152368325815268353064713587017770248218477626336260,308303093242002159461671942,455006387322566358950030393153104514136659898333864975,37635591797640520967185,116986181741193205845914577882734928914,1393962082617943793891023803864345853306083,1267801731894731082500184090060,6277676490278754709718452358902565281141125660103026681297,3723878398533872721526152504787,308310325320560923475486164,309522645467177119419147736,55542771889961713738987667788533920217811145401818,18824057038719933631408865756587483,46408252830416905764208795625849718115499338049005,3727412325679311006136397390331969739524902304318885144062,55542637933044022174668386942632460198209950787071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1733149031399505436259941364064573967040629081959012139218137137728590588122355579632871768965359794770113764469952107545234147020615264499518679221609400336623998383468062328745358297156087497609547186564119120508923924268520902951242254021534012673485168924313964947119209834719500659766159662367927492459975359884462576558423937114049013512044875747167695513455936165201219976141886466156736550367919209711116832600035911277892397085242582993110748648458341498530521823834974713476718067796377800967919795606954140725401711959749653532791611664641649222885275375515635851276771529042905955446277516306272812832878534411782217456724326083488171002211135643966677970805073161289627761276663340011399846489648116670544486853256051561573984465809448647479199226367406911510443698807819742294171213287006752631568614724462564144060336453647947811508239413611111311299364249827283612944373217526500471498301800591739404148903529786095527526751590154019470196706804733585804747223762846677473192767217830900690950862959786813103047534597851992635568778750869343152303555034203156773488975193774800792041144644306210488286790149005168633390571822310830150089440084411946976483973234455755227405699013608961665680938723595680669223053827670150667567407205092796291952399748171124183156077108431576741044746847988918966251346251346861430744259106396235721128342706402481384334415043211484813790403106126756354122345554259945232905111546301955475670048130820508426071183593116990045704865041654884315362391547088592088493356643458104285486351348308455359739737827733209265209242950770633050997442938967574199496156779324989571833303701058100512358558532456520958472382767728771177508866003005623266808800925923974631180131715685496786037883413478994956132728966746803204399084993767551626539382902138063561374307718446053865977256464902584870042139074444080333381640133927610606927509131770174012859175844226928886915825786862108632818246344506833486561395301718001058079713178032795921028166336907999797184680455858668305445907221635261594122600766165363627159803868192026255311373454556180116292487611555283085603231370150396515148542530674453708228893712432421445595095284583070254243369666735790727202942097097021831825305389596373755480256366068237262720631748921653762088525620261333915683973221755412023597439010327925136887769706554548031496411361208685453015307288885535751712828046622962801997332227428241516447639250103969095186011454703098543386888122095326678786213938769932576616453313810405646099727298207428835274880155406548587116549344349598240351090216937823529774955683464622464188563283493500369892245796844523415245345290155430444743115771485056077078073329764031778642489784426080365067801787590451068595669397297524696849087158435351674240825567654470890555868907543846495322463641030090222492615953173243213890490061872086338925491326162721320462986756373010974680)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [766317930942230799525853648876318140070904966526281217,214004812808284462862050819,214005698558260168744510982,189823787532688269209511432,204332815955530682479683082,149555999601293135524216889509277345295,204332815955559269782005268,287758586387105632583099953,37783454024602115384884,170161873984463984051992544605073319485,20771713132868990960140769708222021,309521760131561157966472777,20203548092648288034863021269198411,170161387176930189171688992230809019985,33945864616752058213972,28272141502371922865642855817272415744890755719310106571430942512895501927,301056475002731199390819945,301056917670449015868368500,282921849910683262123779704,2535602254422109768260462061182,301056475146855183559698047,85080734004695224972547160525899835010,27009258235530949961350,228510151756182757353203358,10348547685045066485086628759610913164121351841,766317930942230799525853629063218272423302658939168418,122303824069362520997814548482380015269,214004812808211895094617769,301056916859763688808916650,51428123552052613509920921664411456516233635954440140122498732,20771653705702476055690643487073965,170161387176995477807532693059883771572,224882634860189107213838091,224882634860184715072907036,6277676490278754709715792929285898597605670074754779588381,6277844108074796965121903427664430412564834273785669232608,6277847120962340393779620119211913680250546282484680370149,231611677957548192682593749523643702271648405222719990507999022779779278186495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 11922875875825628142011994139605718333425155497052767901505468199252939176562808194338851309135284716997582470075680416984626514493372413230182742821696571248995738885494198482849225455560034946704766622036514683371261380176644161668434053976937863073768900546902324456151007437387748446872135245860385612892176016080304483470777121618691787214725090401726761909453952484365807090733338831220668434417235962761792975856325495364600699444600248196931868972441893336539221309329957140848426265961215436865629057996686527417206228147850986043634790130045214446898903187956415663433568237394398768013677692421433747967221316851882451810047155017377101757879873374306279326194447120642802683777328190135065977173710434318850794740361975956392580255581108780801748462704703643409274600991300304422398684255733589404221369945325816424934823289867017724614623777928199651242709843374027250305232391793993181382515220497716979018979261573482432609296653173413616405927580253013388009771956344095420591194162627300611580829166150888025583717543748188520630840053239486499676605494144038776812420786932581328119554189922627253385816255437340876302621940799837849627214604434882262386015925054913502097456252550116990081891535295051534586151322883987866811433269319670888083009695423095625743361419757260338517778881826675985244205220034938195644893239665503007658482730411946393913592078849974793629764238996562007983364210387131192018639867121512684075626066487254758770342362395095617273605719642261574600960187919638461564591522752593951810465097255584525496854436209190040656741716386791355863823000996552726983514762525979492042693914368053381419151661721175473316441804551182153607615757277107814086962929263539841525720089219315260032682170688263009857804368616586780928943706967588891560733658831798584469975012430530296658006036846483659368120958039310853777365841989122488342270496604215216073323278075718514632067709432971801949952686709655102920223330934675950307975861449331755758825975656455910158895846017256902247817077451460073868623020109777523711033356157835871132200525745936049349598127626327431453674075764189768090826875545214981068784928229064888469597711278756506017268263811511891100421505854006866702745751039983457438878855539067458500112653286058720673111930514771440766456692717035601223028419170651437372720932609338009907194125799221531797212903090955247038634956260020679568911938462572880509986557685961125959369436888362372164477858714707496503559510153244813270288508797468665045337098490626838454567919440961418262980239134945793359263562080622892663255660691619833898919700217094169362553588551400673968744783314300210226852149536065043783240788304817843934516178781120148131144066466022234899912659348905440676353378228625096503388993611557877404340731686819747552240942447510289274253291228144370194194796045366493364647949873824811807609123603667801226275228246269026973921643108263966045220709777576904121359468268561362881123286874576328885603478043608610163975791447170686404965332660850867282612705781734410215392993256315650672011928464981685000200455898701177087461138013953199389083978474016096501393252036453833733782960459791939787726083218738144)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93544669304471533145245804329006136770422687672554]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 235 s12 10240 (Replay.Compact.unpack 235 10240 3530537526998439384596608672180056476624283295585169896156388452362827920203389180774605277752807338988903717533208140694192559967053832056017819929954137997234023557209986113783427881183076173668829847137397473114511050104795450872864232761409551619172603985484649626135032925564744411606589824592741576273632619652829874367601054079972184525827786190283830994936390633105056356067684988562477235892643777042080531668297668139406835295050901340133912454041821469569205446630344107261329777368130320739485754497957130674730482141969179267087765706779198784039682903661361790018010969301499782370412873853466393072222000244492897741072594767935777446957867248211338894916391821387685531275289159835053913601387311396726528867661471754386846670824157886108605329030176331526678761503634395219314443060668929786726444564097036219617062792948680449547719966214609358038515587141297902539903801751096724325271653545096016711975022010335859519400450306511222342983895742797774031415536551614456773582954996665166901346097278076038986622028067968098175681932445581864859546438680339074691642559922745602057229582568022680474382126511201866957786034843555146891422096655031235841517792362948595284429319439171515193021336453553033337923278161228839533776534151041)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064888417502719246529577290339117497531547463341572096 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10474
  rw [show get s13 10474 = 115792089237316195430743064888417502719246529577290339117497531547463341572096 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 12 = false := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430743064888417502719246529577290339117497531547463341572096 : Nat).testBit i → i=24 ∨ i=40 ∨ i=44 ∨ i=53 ∨ i=152 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064888417502719246529577290339117497531547463341572096 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064888417502719246529577290339117497531547463341572096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064888417502719246529577290339117497531547463341572096 : Nat).testBit i.val → i.val=24 ∨ i.val=40 ∨ i.val=44 ∨ i.val=53 ∨ i.val=152 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
