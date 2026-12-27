import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 77524764762243) (.fork (leaf 108311090339971) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))) (.fork (leaf 39033669476355) (.fork (leaf 109410601984131) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (leaf 41232692764675) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42333143965709) (leaf 95117487743109))) (.fork (leaf 112711552868493) (.fork (leaf 7526974222789667537028) (leaf 1171471)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 96217938927759) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 14844816416771) (leaf 83023128322179))) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 46731190509587) (.fork (leaf 46731190542357) (leaf 46731190509573)))) (.fork (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 7822230220957885309074))) (.fork (leaf 7822230220957683957892) (.fork (leaf 7822230220957885309060) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 6789122479188201341064) (leaf 7969822186296669536392))) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (leaf 32437673631771) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (leaf 50031738740763) (.fork (leaf 102815008776339) (leaf 120407194820755)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280076))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 86440483642843358226989070))))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 122608365609119))) (.fork (leaf 122606218076311) (.fork (leaf 1318945) (leaf 18144022470673)))) (.fork (.fork (leaf 35736342749213) (.fork (leaf 53328528793629) (leaf 35736342749209))) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (leaf 8265006124671624773776) (.fork (leaf 23641983311875) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (leaf 88253503491431971867082756) (.fork (leaf 95119098552483) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 1368103) (leaf 96218610196643))) (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005875314855)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 97318121824421)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (leaf 97318121824393) (.fork (leaf 128104984289447) (leaf 128105521160359))) (.fork (leaf 128104447402121) (.fork (leaf 128104984289417) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (leaf 58827831861283) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695749628042) (.fork (leaf 103915728511147) (leaf 130304007577771))) (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130303739125901) (.fork (leaf 103915728511141) (leaf 130304007577765))) (.fork (leaf 130304812916909) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (leaf 62126769446929) (.fork (leaf 97318524526761) (leaf 97318390276241)))) (.fork (.fork (leaf 1466419) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411)))))) (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (leaf 1515577) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (leaf 136901614182553) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (leaf 105015911211163) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738222026781)))) (.fork (.fork (leaf 68723839311931) (.fork (leaf 68723570860061) (leaf 68723839311901))) (.fork (leaf 139100906021037) (.fork (leaf 9298023808193998979228) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (leaf 69823216607263) (.fork (leaf 105015911309487) (leaf 105015911309471)))))) (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 96718788228421268288241712))) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 125908377182341)))) (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 15503909063) (leaf 69521130762156212991049862)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729796874311)) (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 128107132035271)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605361344659)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 1761367) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 52232909840411))) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555816989))))) (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556701)))) (.fork (.fork (leaf 139103053766869) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976408625308) (leaf 1826911)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662))) (.fork (leaf 53332690051153) (.fork (leaf 53332690018385) (leaf 70925010329689)))) (.fork (.fork (leaf 53332689952801) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 63229100073059)))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))) (.fork (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (leaf 127008828350631) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66528037642343))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136904835915945) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (leaf 9150666052579048063176) (.fork (leaf 61030211084363) (leaf 59930564976683))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 132507057873069)) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 1957999))) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 140203773485231))) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 1974385)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419363565) (leaf 141303419347177))) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))))) (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (leaf 7718330419) (.fork (leaf 16577896691) (leaf 16846332147)))))) (.fork (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880275)))) (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (leaf 2039929) (.fork (leaf 66528440295513) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)))))) (.fork (.fork (.fork (.fork (leaf 141303956283625) (leaf 141303956283577)) (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187))))) (.fork (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224719069)))) (.fork (.fork (leaf 141304224653533) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358756543))) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 141304359002361) (leaf 141304359002353))))) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 141304224751857) (leaf 9482770506747171700960))) (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3252619))) (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3178761) (.fork (leaf 3326223) (leaf 3457297))) (.fork (leaf 3424537) (.fork (leaf 3522841) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3490077) (.fork (leaf 3359007) (leaf 3408159))) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3309861)))) (.fork (.fork (leaf 3326251) (.fork (leaf 3359023) (leaf 3457327))) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3522875)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))) (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663))))) (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3244383) (.fork (leaf 3318163) (leaf 3375457))) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3424613) (leaf 3457387)))) (.fork (.fork (leaf 3244397) (.fork (leaf 3457393) (leaf 3482023))) (.fork (leaf 3539313) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))) (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3441023)))) (.fork (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))) (.fork (leaf 67) (.fork (leaf 195) (leaf 10200743943))))) (.fork (.fork (.fork (leaf 10201653272) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (leaf 12080701492) (.fork (leaf 16643981319) (leaf 17046757502)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 16912572540) (leaf 17046790270)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 123154966773776) (leaf 138548129792016)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 102264782405656) (leaf 123155503644696))) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 98966650126366) (.fork (leaf 102265185058846) (leaf 123155906297886))) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 98967589650476)))) (.fork (.fork (leaf 138550008840236) (.fork (leaf 98967723868206) (leaf 102266258800686))) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))))) (.fork (.fork (.fork (.fork (leaf 102266661453876) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 16643981391))))) (.fork (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 17 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 53 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 28 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439811,43759407108,39464570885,43759538182,28589718409224,151738241945609,151742536912906,310099059052555,433244361363468,433245435105293,362878838411278,59379265671183,332092513292304,340889143185425,464034445496338,393666775060499,94567933251605,376077273894934,499224186818583,62015639577,195732667797531,230919187501084,477242008440861,442056560644126,512428528144415,512426378563616,398961164933269543421546530,58794086435,63089053732,55033827365,63089512486,63086891047,239714204815402,459650896138283,521224621297708,486039175204909,521223547293742,450852653797423,521227842523184,486039173369905,21745864755,25503961141,29798928439,21206896697,490439906529339,472846644777020,490439904563261,543216462696510,208931637792831,490441517404224,486042933760065,486042931925058,490440980271171,490440978436164,481642737930309,34536448719079703908422,525629111111751,512434432610376,508035312357449,525628572143690,244120844341323,239722258862156,525630184984653,521231599505486,525629647851599,525629646016592,516831405510737,33021399123,31409672276,31408623701,33021464662,31947067479,31946543192,31945494617,33020285018,26576785500,66311589981,67385331806,65773604960,65772556385,67385397346,66310475875,66309427300,67384741989,67384217702,67383169127,60941766760,60940718185,56645750890,302267762492004626020765803,274910391472236,266113224183917,266113223659630,274909317206127,274909316681840,257312835670129,556419732115570,547622564827251,547622564302964,556418657849461,556418657325174,538822176313463,279308438048888,266113761120377,266113760596090,279307900653691,279307900129404,560817778692221,547623101239422,547623100190847,560817239724160,543220758712449,543216463745154,279309511921795,274910926442628,279308974526597,279308974002310,279308972953735,270508584964232,270504289996937,560818852565130,556420268658827,556420268134540,556420267085965,560818315169934,560818314645647,560818313597072,552017925607569,552013630640274,379611858025047785011482772,25962752060549764298613802255945878,3723878398533908715133967536280,25962752021863400147132925538177179,311907879299243541086212254,23909610725211147210911,4026765475,36780085413,40538181799,44833149097,4026896555,11543089325,37853958319,38390829233,41612054707,45907022005,129756063436982,129756062912695,411266478346424,402469311058105,402469310533818,411265404080315,411265403556028,33650536567599693697213,394124871286943072905269438,186939257491648,472847183614145,481643276636354,468448598134979,481643813507268,481642737668293,235322603573446,508035851194567,516831944216776,503637265715401,508035312226506,25962752060549764190503219527389388,2525699939344351588937154498765,25962752060549764262585005237047503,110874169553,86178107602,379619974628471217820340436,4159633288820119315592426557653,111947911383,110876397784,473913975381508598435877081,494455678061052546466844891,2297839181240535331792960917724,22068380863841420033864592079065309,2367220645020199975997378334942,295012731600610359648588000,2139382855178826834701491671265,116243075298,3733781910583041524623104544996,295010370147117758516138218,102823137518,102286266607,113023684848,2436495720376259463441191375089,297423793991242605182685426,28042366043830084112628,229723062631056051436032245,301057360662582140735721721,696979375635865440794415236090395668844797,478750269027835068952154366,308304126367774272855937282,113022505220,20203548093857361500525246817014024,308303240906006947791933705,470287788290532664729211147,67797605706495997883648211980384342288,27009186215327559356690,111948763415,37192671763905632932124,111950074141,284130628156466261864091934,37634727005355653271840,114095001889,284125610047548079492993315,3723878399419406515654096589092,2515715418195150098764623778087,302259054529800367040696618,2466273982050450724810612576556,36749283289814641971503,302259202175839138057359665,308303240906033336071000370,696981374102783336584288512231770889916724,37192671561568915329334,23204007592449161808782309384982840,29856974740725743986936144111046970,308312391481982579375968572,301058836456188620449812798,3773395991840173693417729036607,111946928448,115170382145,2436495720376259463445487063362,461828554846790351815905604,3367340786149004507199608328517,30992789678531565930422283925426502,30992789678531565930457468298039625,479958604479581744309408079,70457359891139638563532955323616923986,110873776467,3733781910583005487027845075284,308312981777792938081489237,461828407164757958756634970,302259497341767518455140699,301058836672297609680687452,4248764971648702732978275488093,3783299521304960605267365433695,114097164640,3723877189608053071699988222314,116242878828,3733780710070000138483015848301,29856974740725743914825768682164591,3763492480676610742045980365168,28558900509164714133691705498046834,102283252083,28558900509164714133691707108659572,3367345621852282965716307153270,301050571432061101766021496,102821302649,2416739461273719756106645016954,2060145021257735339904967283068,3763492480381408725488492253565,25962752089563983969367094224261504,25962752021863695313034906650448257,3763492480381300654490599133570,30506011840789780536712618435154307,162184964378319173067663356096038965636,3763492480381408776077034000773,67798417171261757632956485501488140682,2476177510334501825987165655435,114094018956,113020539277,110873252238,305885979634683029876969873,28558900526089675536221329599467922,241814238730091270764695955,461828554846790343225610644,3793203032468739777816115024277,30506011840789780320504639868670358,249922448552422044946299815446302036378,116241764764,30506011840787714231125196656087453,36749283289818937463200,305895129976429694563029411,34831632655246777520549,1328621887211119427156409704826793602191785,696981373615926283982748220930853237166507,696981374102783355927101626065837685215661,301057360662648111433388462,70456386216624325530816945786311741875,696973397761173752458366480077895551160758,454574999821002989960434104,379620269776376397172642233,3783299521304906568672933286332,26043881735241000870702729293337027,85080896283817780883480220993607143876,116241961413,2436495720228595412469614744006,696981373615926245292694270235690526577095,4540129834176254409,32321614270791040504267,2436525943521749829172438077900,2436488466673677744489534001613,34240472037204135481807,102822351313,3793203037191682791817545257426,301058836672403184003355091,32026394321216353145301,25962752021863695313034906650317270,37486702611429177889240,459410703171527897864081882,25962752021863695313052498836492763,2466254643221779512487256396252,282920816586820933505389021,2515764992124333300175624344030,2515784337298990663651726856671,2377133843235266637691430244832,278084522940494462989242849,2377115705658155273132728521186,2218658173032152656622277759459,2466258271770738336373847757284,2278072040624450910164612682213,2466254643222374047011697201639,3763492480381408751883483222505,85080409446555291025279223808734007786,32174472690159777059307,32173968282603196322284,27451601799733551108589,34535655966782998516206,34535439789602838221295,31583672463447323906544,29517529023204852634097,30107896891158669955570,36750039967126250623475,308303831273912288226480630,319167042423477278177628663,423142632894712303955415544,308303831273901293110202873,297422908529495076428681722,308303240906033340366492155,279289906697023172663087612,3723878398533908730530352501245,30911660032861337989466484223644158,3723878399419406489263939424767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 45811300851175887124874894444418743533022898776075485645092039968201683367030805007771184205581224687902794818789891388223200998853417812714903124362943868131901972947254323611407802135096390859112642795297351657817710898913558006114817936254750295578412094500698074401119553529846980949447087078186203386727726172033022607909809899584026931437112751535643910939939176534300133719439329789024459670931246365124790278665731945871901482704154631084431859762557743349143451752848198472327294098723766268302424392572687452349453595324601022172656724043495857768623814211574160454936000057357900516650748269280778061432849817309036561509889014520112160004384276665629545225492120491314772040336349807904038377291126095738447098374776055086182172610586305032362370104142094113605534074766503157524577335352054564849482831462532417599117941091901252866892987642805771797785139923484453297719271383983229336443185113433844237889721950738886101430908535046008248561336696582812362753957230488760959068900090991187843924925785367757444750814243881632548777256947535874920724632700728442267221606755569080671746684518858394302895684469585464328563003309512405867201424192922945379643075966820919994672838209594966985430522749169175127697637648230960362723354129642590639371433669520995993024773805750948931477760611509857146800866642853375283208308877974819735354957778590483480181450821551216513464373563540500435593919988209441513263620298290291522191890428836001454521795256345848431013135713198590756769463929371905311193534924175324241346126454806676432062650210222688255382424771975294497230526668515217966260034596806543953881444392030157192776428840040652690578388649537930075619015654833553547816296559775591212894315178130448436188820167878032027715100238727588413911862554426455101017588492805042155850734094918129589893652329360779012542135351240863153418175415101334505784705062535494949887611756259565623294891412709160157886541908067316147652020943281860804395655086202579417283146794942867965614508283435708075179962524546121570636234504491519574618287054309019497771078258124307879283259695071630299971294165885086000142266585231412859406980734371709328652558985965593930510448457613613037628868180465789083676916074744478988893783735160879754968978067692744439852063273361510621373352885636097129124822069536518992928311396135455293858279413729815782099149918272599774433455807256927050181203379632571558765741336533263960765478733368837036369261029475442742551869585393485104364366810341201945715921322673318298146192365775185059278647775974925034512623864567314956539328649722375625413132932515806838048703662876956582421783815543496651137660720471547866949910694103373504522605565275939911260213613068885671812945411715415104812418538918428575856825883923992331810290491548005847354665078089203037836157144634401638496834762987690994147965403742668795968587750381356123162473333272611922489251527608343985582239036897753196358065457723614030426494743837686045357512700744386855018830105296377548730377153402088295967400841061597879110449033176573160358709119698865934153659623317944346637032812571071107846086929231183743115815316256522180455757305494339869311037809688197264527752095761174383488693401953724910973659164276331322099402225155593026505476172732449031249033903024718171880989461275616445051694352146520992228792767433508042560130491265816366888517303499549273908839165837950006711726658483826815044921383390499610793737076526794660468915942069879782361629196258140696641151066531218306913469685113554298280650195904409568366054590433058725145326378077481006120904702225795892879424630592830323149457756580062262311809449599048403444080673940069791064340011032613712277108526833326092868907368854835641985783778914830191463991667632757653149618118509213603932269500346932798029443905135446832554360868040251039633297518737456613881546576089971638690509810537197678415422315522157438935778422927560113203162437297029476537985225416218940744918516381328521915095007730386391005881242745426932962190546377433361392874853836074042963832376220617066726887502993402002789999394927345744358651777573986265481317852802456497010130848001866778377319968079558099646230043439404323131557428915443105627432546296807660973500402147640965878109098386866986692551798095751324926819372471116372998158571574212550045982626871771137026)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [493256788495342665231176193,115168219652,113023029765,489619974782594029768020489,282920816586820935921308172,282920816586820932163211789,282920816586820940216275470,282920816586820934310695439,282920816586820934847566352,34536232493508411920915,2317687329479237118062435766805,30255578934535570723350,34682797512225863111191,301056326636048318546350620,1198451700629332496592531132960,18661797760682384564036041998733857,10973219009725551671440478988188869254566253090,1782844033573171253326130909734,249922448552422044946299815446302200359,2317670402009005334650303418923,308312981777792936201654828,30831778316589461103425851427263023,27156778182317086839349,35569592490168375710267,156867889997223168094216690581917798973,25962752089563983969364895201006142,308312391481982578569744959,308303831273901288814613060,2238410805652363463629657444933,2436488466673677744489534296646,411048357058066173695496776,5709671416650001142840272022768066078205317706,3763492480676610673863373525579,2416745504574418062178744144460,2218658173474874514391306998350,27599572119661793907284,27009276309303088255575,32173968282603196486232,10304672454428764718536550725423707,285334240448990937893737053,91354468772952370909614726412030127156140657218142,3109858921414632362678089486943,2307797108824709400086336639589,1822468997229237788991648174694,2297837972314715717163786211943,2218658173031540118692564701800,37045314008291889779309,2436495720228595432264582238830,30506011840789780536692826153128559,10527198674531214373496035311218857674043691637,2297896001934901052658784932470,295012731672674566862410359,29856974723800044570495395249558136,25475914766627096899847911732515449,15173025213057470253266557074018941,298634195532362128828273279,27451889966313866498689,34831632655242214118019,1339506269842891821955671142605384213729930,286547741313379242513240720,1372184672503469469728330842999769879417489,3109856503562993133419739550362,3549179592655147678,227305653569584767202824864,2476166622032429292946103636642,25962752021863400093072132722430627,1361289658887129437629985902476271889814183,2218658172441244308334932791976,259947093583189105867264684,1328615239529489181627798853354296383771309,2436561009897618968197820125871,2357324384901914691888170341041,2693894148418124077380078539444,301050571432054504695730876,26566230119793120907965,2436487257009826217531498336960,4143813095423578817,461828407020607583086940866,2218658173032098613426749313737,3423140386208715467,32617194547928806298316,20203587747833760903694381546607309,31288920883831541240527,34535439789602838319825,33059303711606328693465,301058836456188616423281370,84415795567505076860223833260879024860,1782829525430318214067821089503,3763492480381156539303864472288,19959772940112653781111460082586337,308303093242002159461765858,1355848464654430051046900471439995635897060,301058097577522590191424233,297428369414349415783273195,297423794045288006176936684,31584627239762734584563,37487819466748268155638,2466258269556516533790123365114,302267762492004611255800572,20609305291146395540861064503235328,217632180869227479251424001,4413800345921786630,256318840042486368486101767,30994037593426349195068616033833738,270832001364804374505591565,478752777568851908727477010,33060384707474399073046,223678285904993688700588824,37340732067863076672281,243021246520722781740602141,3723878398533818590357076349730,10142403264407387631154403240317736,20284826335851861729320266833138473,5709682301696517132684382637595283649372754735,36602375751210209678131,290177470125147744106058548,304682366351142062699189046,37488324131594596029242,680645826161727554313344410589044968657723,4594082886394811196,29518339688731844580157,2387034943335826473865392558910,1782829524102062568768185963327,37634745028553745961792,308308554216915279507198785,302264220284781502705275714,264782354121762259545854787,259946208121428378947195719,279289021235282238562308936,264782796915679820830970697,454574999820965605759783754,3367343204443599790203704841035,4209143639198070324804252406604,3783298311641415384663353430861,10304553583165017636569135665091408,8600633083084024112648552952435537,1263270388335738592512214069972866346652498,1399406600569392496240034042899679520887635,11374686894397593926383076676721235729590129492,11107110617132178985172921622281200169293321045,249922448552422045979533735536020296534,128617809089700860333219428829049656055407378109278,1842276036823921285408309908333,168827047389984028249157643444226364272,124297422654317610506259182492243858290,37045548195469024039796,285334240503053958722786165,305886274782577213576647543,2139417916241367092773257384825,18661936406338383502072091277661050,281713808976379604833342332,2080014525801965732132583763304575209902975,37488251812312495723392,461847149182795861154796418,1355827192138204139176572763836292007596931,305894244640800547561444229,19797890041790804217986280237175688,308312981921837736203883401,25680462072496139047819,1822460533715320677875035837325,156867889997223168094216697181403485071,1328615239042711351140158763148775758893970,2525695107773648283055474545555,680641838234351290371258073467804696744852,3783299521305050719057461842838,2287939287703819239665168749464,37340209683300512240538,299840169314225702336861084,718439137972260104121897301996009866705211571054449567,14605048427976389681144970784412577,302263925118853128749945762,37272306354354142867972021413906551431710042624933,37634727007558166057894,33650104048291151483815,31288920806856328876968,22433835080338885350314,3179184777706134175465432159147,37486918810581583500206,270825949751560991858004912,308312981777786339131888561,165507790493534478637549062653671510962,297422760703314519340651444,2466199027616472814692344632245,165508845664166816708965244810104017847,85080896283817784868445319669868368825,3793203037191682791815397774266,279289021235262444668556220,10304662544861459577661835069658045,1388511583788788598091681290216616496862144,11374741344232656110176522845263630674354115521,6032620893468080045755205474698201479607885466139534955461,2466253429278373500602956256200,305885979634683029877068745,28558900518836120726630940724335563,305892768649057676350329805,10304583293725960377582953639678928,110356130984212423707652364366750628136788221793241,5149955419769191545709782907355670434798435970463198606756455500682211,301050571432061099081241572,3410844676944051663757468946936290063729694498933203882571809678070764,29856974723799454220641849069540334,1101584942323214181522807468286983732678180488249938927,128627755303740466224549654291864894583714433897458,128624276387480854167262996789136448477811091903477,3644777174263631538324915098614,3109815400085126236027799639032,165508034338052766886113233477268280314,34683914569881133913083,3783299521305122741461758972925,17039772999334722879350224727990971728993457150,15701080468230212646199895975885553685433947135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 45111728658160318479651239637869225199596841879759816108243030337258749575443726251515546846598495509501835936475792599616809016379455556226427609716631459823674860145258904960429981329605350836926478098147621289977513572155007456992593669970944332895946447597964900382547660465790577078674322577706948897693825355757598866115578753448562212647706746805209856137189551584845229559937089870302397948138487756159910108285025962694076400059485084939532676175053025788115735148678490579592565893226797340729625188908249336146083156830599145515882415105051077968966687972767525001564143796379101346754560015573220445749552978663222166274340419679822924920654438645106456201961484817882480227449882421251034854298151456890446428408456808541946840947509881298401724218091098591538836264437701725719941203242893905064606704005933276023783164494623323167476925538046149722783703041930627063022950191786810124680812807040874619782577039764238739685590510196032267780713152728547209448328080200544733287899751295295041503409421255376818764175125465420018129802033103348147305689224337635436064556749367712381430022599717638437666343432660009700255720799255344879907786241343898737087023385996093423401219757402235773311500956351337179473671563781209870200900283370266568188494774212786407474285273064254488263958957906128187315351040764865870315617215818447029012549900764520673356909083025772265301236585744750159482929668255313811320175141245062907094008476715731576969870068219285399957742837243913103427335046260426768745578750307871971904296468141548911101634547804148779357392298717887027916216837718878175562148364672311998407844457353005444373155233703860911378145372251249060002453239001522713997217841961666222931655094157928837294699264209693632869028191414772704342483378466197684114537443047241316031934299905182884059688241022511052621250636446329560785548265381718141000043866768482312319468464549132852381889271422086813456986168827096028662829083523095247623728853730300361430512408905391390398971201840896791844033810571071157836530784866291538151476187746307903671130844312834260287588743593238896394638833195607719896865641327894100626124197397472130470462042846624622380453468762299760717247157645660337275571999265389113953046297247367115773292110356556282148621379319007158221064336024572332791665278782183169587617598037988197366852560662102083936964174773851807024801941694849234456574872848034338187972237318678798137159667554939716987081099774908421934551735053551526742406484253185074307191922735504184838936919914215832967348855031103153340911746755198066475352992126506078729751880897065901486641794225221411946700426456104474967073329084863207161893171423615667131395663210050486317952782600832512956828972414971242374895947367450871508534392139974046068771479461732656316573359835733847636319075433276000204687167665459415246040669990629478801017519634542727234321600567118982719333639356632119087863499063349090966188256513861927627278771513565661895904686536251346311309245893745968195454601399063143798395729096793457379065851619733420411730037596360246279630510095964011441256722641633398936175898040351390734492651856107519536221200332261161691199729571043996268661303033312165080378906105640346538303458627479080690453479901453815110555017540455172156989220345658155436034376953987705313887622130622777577341011448786765498209599445726116901472376761167297713358562814618789996509349107698783816034480678973619752449383551734425780999870376522605425630685972780029969001729785010807976153186359103635959093339364756085967456505583107303760469414285249666754747872239645364642177164087424518006119493055619630841132988690713776390048906536607946217243296919600599022052746533523943227586354809929484963206448972287522616999507787467736023066276626579441545774253825222110609461158896949907995192466199178970757744005471721958550416850627134359319358834398015710823820)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37339579100177643246595,4209143639198070324807473796100,43734426000197249588309046136642029912069400831210357114071995165721924620,270822702007711306288632845,1377619889185985844709109853239239274796047,3109849250008075445639591138343,2080014525801965701904715870424972638721066,34831578539474889774125,156867889868458060900203347353665049646,3783299521305104727055732282416,980081014338009270775059137010055346525235,4011143341606620787721134806068,1053656457583983062156214042146859813224137335150679094,980083674092193914413082402358827340207159,538805235892018405909474348753945807533345544696108088,20528215261982803525615111791055929,56377825827973983310906,3723877189607782855722345993275,65772301993278017729986757202409155125683859690556,3367337155829698736953710187586,1377619889185985844709109853232639789110340,2337458097758224101335254602832,1361276362793781473747503820885794070598754,116928160218538359534535523171319171039967388144766,35449795842965270215949464562256676097018615374109887717842153970797679845,308303093241988962637878506,27009276309283224032512,3437694363555946658337613538096414307347279483180754851778074533336386,1812561849104081660692587812199,14848506667860637198618251117598057,6253330184733356156100365035124921608673604409080214590905,3464772801216373339904084874012180270418526941078547509224468495898043,1388518230496655183323147791495873262360004,3464772801216177144555893674966042107036640489043135607287888869234117,1039012693797197509576201731130302405999381529411211640932079692199603520419121504199859803612,51629138001996025699226918044214750488271769140324706184467939,15482495632724812504351850371199246810208422954822784006797682072152039011250456139236,15603949496481599011585790960339299844889450239612339716662750025227110078209902679551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 747019332834742522745661774711677957263185498946452056185316458786593554477458967652371704054852820743392641744581294246856054765386878387556525027342956854827469399643136571874937542768119761577740437548954750638847220928665321543310105324183907096942270623612403566533492511197593239298737090967328702940612283585330942142412521392883414816582403964362561299894728318672855137196304352280287549911031193769193988728196172075063952949126796301310110392847248342929802942096620291987091917994530608201170512233343192791466999282867806864275313738948195358862618091577111297534782220042099322658290948440890496877333305716410571542877618266344773554781421392787461080600202791715672184213024906906399564726727402698804235990901702510116466518473411844184177966396127406073187958418825406149050045971787605073117264867101967582818490270082268497085660008924436269496720508462350837449285033094028287669263342480699957085791282545696449725791615935295889938422930948572195323770326734619251755247460090428955902444613988239858538482974892945115302805298068468376118649149091874019889772791280057583507790372046752925289279815686858154593731941416403192151584008438873352337290891081274274556974847502640896027902842149107119437884895598526605022064464570246444019400654912165952023143407667447136486082460602142032250660574034080759672420565161647551554955208652763278622819827203561277480547313845711159964453445556721209936479350578132241040470169371582387490663891049445857161536224382935361488783822184913712896912360081179163630057099130288180125838836811784034780211314379828725228464949695777711297564613633551507662032185663101265356517959092068080189163583904477618218942529158832838636313101843054941903796745942233346042300189991139897218324855950478150155595507729972374051593217376435817869486212590932250462718123139121656140655243042650062927981437870657467253437039047212279746626187451746085894093034137130233648917411513656482174810179447761728447142070482000415383950562147108473758962407325325620775099249959865113611070481653187775433394269000102882762669216669501239000783731745171356306398100372199489872927493421171205937201775256132050084924442634213592716806064813865772942325972597332462434252222529298124090469419036806575701205208520486253312408488938908188317131692713786560685430345860244869160034900367880526400925207273814826486729086746559470972224661346134300353555167869976750428830295816769842045998529529888448549644552781516031496597994731881142054714700248053878394762690533306907183758676454383700305114216717627728104472995944774436301906886455780378479930427576143019457452872587597146331960906567424444211507962311072841780563149110300091700937800553539597701033069169260688304183273694975192173959381501300232138894868306469259707685986092794232139472137727236728624063298851535225689226266877865018274048680516442528583501450209595847860623712465130558708833362513491005413250734434851023772993466)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2525695102903041231291102729775,2525695102903041231291098568241,308312980876996044913448498,422945496434573342670480918549462009699695739880105871134459598392,25962752079892577376419072032871993,5709682301696517112872505862614483629014390336,32765309057824266589763,11285418562108652950893188939459384593281062480,4169535603750519754686030714449,11329791360822150714290878938725269418110096983,154205296017726566737744404445334607448,11151407182623355852711282197743343630145951322,33059159596418252838507,8028959800350995721043191734187253642077345439,1257883702847407272653900191397,696973396706349789276969820066295390443201,1822460534305670535827316447001,404831085163720419809997167615505401374596319713901896705126602646,422945496753368344727016377191511319335872988504711692155964266495]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 32921589518004328213017768547336999581243210861823868096196348902582928834990327550278705605370301904352952270875389779796214351516925056794171508320111908796201474461099518793461550189449270002635501881155794452666071730863112652881220883111544897666429071732788828139397613185468461473881067345739247543300819656209018747734737788323325553151250444245288653188156276616803216286507861068902787666602877808967539549641001985871466515929859613666545174464141850105905690067800373187603103354154998673379635087412370961061644757333554151088084486829164692999844929789615682670534232970530325159218221636662237109580007766020895264753376270531418843265114708812353227502846604277015719594956553631699493771220660542791693073297095525950268576349726863464243811841635809497827301853981468385236865418880177787975364642146214551069357150256593040254749077524427665001537150456811982611002557866190461455797134485213842365294419139967386061293213516865892887018784616554797631951506754063546320810261157755494250892481168771448518423845727883095418416437179035150519652528961877938277167209420340821793447405456736946957221040826614152649144019847094450836901877473488549908736183158893692385725494142700040474743825051374631393960067780216603951401574795156514776287161918762098468685974010820893663611797032037995622021283078690604068103186113548459137298308494206344881009873735815832697472126217304234504915463230723361367671454072567086603417897912243716388109908816167043974056737989666592188280025595179805590614325628308042212712566128057543549449652749739192157122153605014459345000794039117717977552156969912105262425342961418524245305445466777758539306000067795379987370983915545441702844099745860106634606390152113888775910444015190888889944508804013508119294863207187647408419095031328173621625788508271429219596039853981511530547186248718005758378666252187572714141560769852848875672447061908259667068669747159557604676734937363458660240885832745162051193123719277301877649149427000139256876168980068878238051333563127287908643615963324597173384446041827646708043565359811794426141980301090905868815162304768424696068275048425976030326115845877416689827072880181299398634126283412115855369971253363822749148719306216063805348002728684766774544944814122199367546023242865899623703294917393806729997233741160910893656947365926929539721017569430893944911873545927328467684083697343855665574550033720664874643135570467720532142753833630145085002591886072787736809721957519691388939174538020551831054776096051280854769061858413881686800480199959359290408358356322964595661341829918137076841472870535864832094978198467480759543788920888744357096779643324274403779930690418972696844299825058713532703976277252217196028354261395267808513977113507989097928809946937921606900128909828990734418707116737471592864259868870626261978501780134373695006498017077397432558455588148973)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [411052931922660649335396352,51629088920236003743955190252619874230919889977862491539937282,28558900518836120564490359022721383,232516745622653070141716348144240186315184790630479325535037247664505893067203,228897690829105265434859922191792610856156431732681976860204588661788609485260,3109834742898240070093789534669,26043881727983313431868122499684817,28162252759756014182534367915099242676887078107987611587737258729960937962,172635264422349782408712143519458493273979331308296167809259462885493991460237245260474034587083181088562513349650879457570003455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6847595469096979599711117532389081248262691392853407714904106453276346766897361252905683187915393931707497720052391150882764733313413330371413445008054826378885255944578292408428720318008011472338198872625234621101532784075277464196373528728212230465976522520456198486365657664435699325402126071201988562576932077982937018814626275548591410994501324001198384519424113445942135592431220032864025655759800697069534908139455895807394974232843455539545078688197602905472951656006352413003653554138838900097165935905013766834542877250401898213110870236188449452983079490390403459659996438714392070026741152082711837733929006756140618653432375528743621967357305469644101914884287153332824521500282841700933920623816506355563818850682261238345652230845921151850669129804852978730640109053176067743645639113076943388886472235737596437045055702758094450636130696348104089454117413358331233727312110654453489949796236047560941344679575893814983553131506117114077356961808477948207626591664742816742443014085923501686423894092613539277231673906756895614883766502096632479695988889395569268787103083993030697034910234341718842376717507509733266515694088201808125314949795446547074617969309773247082461040426970183906762063398669686651285285889294509762847039509475052393924756007955819386362996307300498476643489704621773586405322226455246967607674614781325903879161779232484077846940185722074582655917149375603608873547089269494715546873522910283679697976589146611997906418160872735181985523991232348526062754034093550510932098157389603881544014846040773346076415310960930400331442668603069840094341558015029548244585878027071122241205147732963576760507593981557894408393761073730563176375153348839235047240224750636333169388048255018672368642963963218506324359957095337166586131409314350733539677431427893865526054496611046029242097683731562302977500257041620160100404450191230176623266244328968941379232627793169411034185796223785416915987848460606804065480853198633450744419837108200723728918062612856914342559309481138867039094068399945636902215351291883389525834689505389823162620910279411096788158431650659477164117744334265899856947655446960941517098506671875171970162066816387320387158767981980243013801401038207180714511757713028962572588584523728089590530282418227631433182544906613983483547229648109911282809948503849859675485712957090531327062377060949166375795008229049891083566089113209392460391916609246046884650490106643766304948922868499935346393279573796894525905619190505338148282931325105265046457382036131708063428330354496487020725359533282281336418390192144038231151121118309633379622314650886061567435384225072852168304948104498684062346436275748698881235387027948226998887684220799247624356569883326644223697853565349098936309539093285931398569091979964466650)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2297839180797813474021783902846,217632180869227491599456929,2287928407223778674625622416077,3549170796561996494,2129479336930903436314551294672,513810151120622790387407584,27156904261108635736802,134469257745065513670484296838644696275390972828389,23193337354678482212879575172190827084369091283724559902443817919616702187351669152491,51629088920236003743927965668856258377763124549846786592643938,37635321559668350360419,25962752079892577376412467714366308,3763492480381300654490329717605,229721734285345357396646760,460776632242726119232105714733325327461847448583449356086278921075,20689840638550384544065967921699710,11107110601842649133231145708547086995431234434,11374735893067915120509759269787884072921078660,37635645818847963880325,2525695111019770718121760627590,20284291498607521620078488072297352,2466261898547962999687217290124,90986684594548181072114186040016007231388501285773,33059303885337755949971,11240555708929387712333433741307189984253352860,90989450175514240184911214103363960632233623690148,3763492480381408787072150281145,232516966532475813256719545494137325250822110188494185615610886060824276671425,1399410589551949245265474838135782413835207,90989450219102950048063688636623782169177954589642,270825949157147413696125944,1904778989834041862199046516687972968454734726665361788515532414559403015427496959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 767620042054971721086813091741101463306041602719339760329186959094396984471361588357009060838234915337553342537894201824907706960713071835949504801144839434075085144953125777362174678158945859800183026431540741501994960871654147690112686577610452581055758640824686111585361808134812276815292783969672304171784292014519961684212806093018179124126885182433012521269580282964092710260309760912395648019169834035006996262001112920893605134700254102596206442314091611842464326656084318163282847745527519634827626808122011664655121099233754948477394876297793444111579655855445796373993067296131744253874705498077008223010244672038407288221369795461136191760308990180710089029908871352324604289490039276232073682141340416982945819898841442649891137531594933901225558068158106779578981424829979813053434123377291421962315772264053796448105457873356747392062027266139720520727314320923702727412902045221943095894365157780408302702534253747472047454305431706577776909428999692476039721827992386183232105631384078018568001482241209214301580839434561592889022128893348661209117557656034687158213707748844257299829602502338222892207487417103741946576128064359628070711025452916933920800270963056022642511604093648399284524999051074162525451149001001337561841663930587755230719231906821473123148053401242731968028296398322574459468493054853465544131250036160709968513142355653196667082938828794721245177879995926413849904212365275912908535068900574057963909737120548660012567547576992759517136732125753282680559034380858910440138282497813713936990832842585782888171916043544945576762677932635274357284047768750240395309055255356391912950622237835236667634997091126285576538524353651460701820516136687459108043980752830864662992505120142782148534383873746903667849447453149513918115530918535329595052036813565949928817906989876063849886414551662449925591726095300875578151252248966352043415885949499022984141286874392156625787628698574861177253325794862121612800567596548245599793346893298413425996952849556033456849268568009177275402158761484603773914512158663530682171797690741605036404679946809301963411101089183561074701756230553032246765345233874873576512415293947254756912395771594596283593130214063233951595484772731694840560652324266200472268221228150171893285544027625519397879823158631336118698483322321937641274409068519612634380762069000040215266575877957494799603137930568491772351852469505448939594716396447431971677754005261273617666053953852251864122300604040109339950103398073716394415745515946569265273260661558260226997597703078858885891707415021535388093704178962517891961809227208135233253173540676130702191183779388596967197559421923434825945971985660704752336708180854799341175254798369209391543939552256063601741338804565543373365196602877943611036156974003833332316290044872092729785758244245910321510234724574199494343214038928553192337666360691900356886957171428085)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [307092691520710050530139231,996466415063528699352678537741120797547621,30992789678531565876379096182627430,37487135018548069375091,304675871025422751274802292,307094609675629017053273214,72450228210301701258760147431847206021,51628672045519331568585823077559461136211782888227016102812806,51629088884311197372106373762221032425972350714439222736886919,51629088935201780510196411551261991064777862671123535832718472,51629088899283916271152141433488232615942491180059337656540297,51629088917242848390674276492375111840360176925591436744629386,422939670867228333916806120955939296117276891999741910877257768075,31731696813386354171020,301049538270257989645081741,461828407164722774384024718,259946060457416992473521295,1257880076069948437562737532048,154207811066232817224112323355423153297,169496042942964940166221211503758548114,253908023169185266345754480522927447188,736403917659438176521498496145515932071051853007821974,16414704314583192586710905811185851363873004695,2831217938803525659103584493666156252163290660195831107925027140693149225553435800,9168609895973645505203130618911898,76740315851110093932074312502039950197749432121956998813260956,6866106871407123196603442947983853860703300787667429268638,81853548186593037870064481060550849173017295068319,2545513032424336043826134097060,25962752096825803082440887656815788,286549217611344895998041267,65772614225492192036158816312672763367331555646644,297428074212398826846362815,1355806588779701398093767118010598668508371,34536232493508411923676,422939670205163319306488910810492101672492474398235783124474568149,19797979183146072394007623774641622,422945697007493946937975032066074873243717114570711031829463211489,28383418779332989189789974795052386803246204534946220205686060597518441960,8578337504407539038082470946099705395716092070999408405992161226484195900148599217358801438940667,419653885036962326484364699858122101052883815243716768585985170943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2190772443142683316070215302424530647863961649335833099857706537455745759798094630770198398933222966553986986724628436417912612025725621598100148373639390229247757100197708447126313140090864630967814701368131206454592847366362597213542526837290648636510918178877075534587613545768285501831088947661851946464329863756658683513258400989369259842423865710373426503696740463903309082816245811750008685634117760946342652060593709436829695577855459227940817632288281683390642066385933231628564321426176145403115636250754120810728483772071783805136481402522023254887341095996623261527445998965455987098187631946069048624966237343823678284649133979928811704173535274398977536418082750140063393849054801547685859587372560356457410059116926861923708743645817599840811222852201826883601639606324576087466286218804184280068979772612784431977483166815338907320041136769889434051539892845338540582008727375720839900591124435523206799076625733288543219491558338671265025728965633349548066160011459710460425699627075689144983281426857151429887318048642684455600872452943731514212011882138655838372153911125016224390283297916323503293137054994136434196531954558395756076468700588581667976880650619526943415322163859409167666450978515737255975813544171322679942759590123654193378776344300664550761034372821327179446265490069323386538083731977921355156700446639190888094531634602134122927655295424789097304497332841123449992778598740296349963941703433417537849988123331809221921695913653082841601605148803684723455711630587482594673100407720881667658599241215227377436609351880576409893467110584204807010630194160214838739574262871451231960140664128939524417727786533500824239156224967690596542014796549209477065112728335153787850347511932610226960276421118231683787260747033752309825960702584443174654329493400293261938557437685831537870157550555900344447431270044158826839727594672629716415634247706271888720896383062925134622315961468223817624164944535889435594815154294737918554823315224426605883531428770897995781752604184169347663278899702687015524979319320132760880998763070727348835011417319923237011466723262894908397408583753341838004043274375881634228512059393403554621590962328694443252550982863015676528985553605513620984132891153061965930843679858860012725287395639447687475388603019269478901086704881241522531031092155458919284163932421061807753590521563498051478085555094840914668358406599778289832040154035875474141419710444027554415990739771433482533306197953021872608785096169391839710569753824823760491716192220349381021828304142702430497623026072917519624716429531411223781609473775170266277142537737493704815227190842642268594691594399842285842510153309330941064436308488352591041274132323296364853111057608692350667048663261320811330029975307125705222348368690582106734457738117182481506637890978983728884857306421281721394575952199216666401346674299772711403241106772928155444590032033822849491134338112820082694335479360512473173068291309189741554095082837359766832318005883881710030646114821620469930846022089648210268354084929441368263252452066199180)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3723878398533872721526152503149,307093723817687866930765686,379619974628471217819819898,388082455365773622042763131,31140950614475461435260,34535710009978527063933,28383418785915008179273405716381935766782071541989764896918134074245029761,3109856503562993133414639050627,6302379016025868685443376639790476716861460540328302780295,37634745028553745440648,122303580690350797787218416297498255241,769322778442371271569409965016762395270765166394777482,277154422952923298767151708064971562893,6302379018583496550772456746646925174114955824726184730510,6302379014197564342084386460991175968301640648175177867151,20689919883639926588595785784762256,286541985749044645135261585,217632771164993844606803858,217631590501355115576172435,276870579048012423661756308,217632771273133012221829013,284125167181539904188718998,305886127208628989461929880,228513546407555638888898457,286543313968674341890957210,228513546299456053692473243,217632476053157044691541916,6302379018218121141439731017096003965935885069812201594781,217631590501289144878505886,489641521192214451626057632,217631590501216577111072674,2505816735651153912537017622435,217631590501317732180828068,25962752094399687247816815367069606,14604384811106233513545798992404392,119639688319679757180272311075300057003,1257883702847407281449993215919,301049538270257990450388912,33059411797997385588658,85080734083975371739830841334800850868,3644649025913053013596536545208,30505942512520507894598563736068026,1257864355311818869322107756478,20203548092649026012749746251636672,3783299521305122719464814518210,85080896194686101006411829217623580613,51629088884306447090355293888439792765331160924955531157610439,33945864616759575322570,36454369571821546250190,1143451118226271461733022173735047482679616870129737683,939916553892766595513897178735440815687295211992653783,3109849254287756101743765594072,6302379014198724029837365624558172247346834985420315336666,2426605850140027918066688134147071206139949549705605960567401095340000,7699796410950599523878775613318016373481232774391632044001,301056475002731206907928547,20203558051784798082639755541618660,92816639367300362675277800731288269020126487650277,1355848463680844658961299962032028170985449,301056917940763957074206699,301056475002658631892738028,301056917670473209688498158,32174923050122514112498,270832296386538385075478515,299840168900000091882528756,1399409924938080167488070440100663796703223,15603942082169495516559411501251378945100316983586615516024112246535840057054966226943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9847413300133186072365058279386600618542435362719184012441245662386524364162526446229268578601993116099011130832452868971481864097100721102493414274275722119995814659224733708740097653904222053106854703167907631360545581513444298739129567014672349035479191850078840862851652097762812160046133590100927364416425171203721474840926529490645213346542451289339381158389852790359016000067569432830009281682335754077397531415149661639533264522212194995780409898559543549474674045571972748993062797524759874135633638874682391858028575442043523995518638919320289998986202993667014420953645859666649261724341553763225786191076050839446280744045450565887788188694982988197958154020278813959722353348917305855825471061016025168067956363525855668171737703709474442216038735943030657618456627524916066104204512057264117834869596695832238290352612313466820103473852563930672707070715545214090123337547286533977722628156260030616004708323405526450242155419984404025061425068158896636305207989117271258991603736902283953155135515537602041977453514422810625065766487082906180466741641079968386884870318893184854133039144868696659582415799519382476768890441442614343226188122278699173170558314564865948724494510149930471486269188083563861866668695899163553186330060287448332618403185361493449400274963193846328751890615823884756132698261987681026907210539698635128693286889873947078360857665945076621921823034834006600448418732297338568853990293453497639902957652070876559795793471123562180300678050455452502547799819044333683159250387416651590957814483639221689126981797906619372193791732645337642528748478383825555160915322455387338819202359900094313344445433474184416179738023426402831212002666765114348506229670477961540267244888476641182754429400579830738423112180911644487778606954700482744966977118781047404930271094254294538631030374628203705335744915817493775344853845765480436786883403817380059491202759858701396605657322329198111187830189011626483933864234817383427673914530199051523117876388899908646540370278520264457082469988496034836395893164200109349623840065474677272760720868329937711270985704636521715564697719924473841093118555916899169091581959687962902837802268580047239420800925708043826787103784712148660389277494741313699303910526171267514273639275460512937075869609746705642205100953128130460514162905396536478965627535220584517879639555528936117284787543713166920130842974810376400816690000777832692058643719362857985803682938592467177869403787857012225958056526030681052904415676656316703560539937601617472180592618861653433756839882364821256128748345299605379360870750649967128514357382875227443151101939341319767328638047617480798367870649205555814424073643291009400366749385938641479654966602113019557456572140478756016398352864449776832757823092470217561538818565733097943945063172342337148807727052662859987918966213742662941989961278360466835949894356664297203254745166951015153230537324278175849460224046714259400095645497797512374977321932536847953362581199419276235989666473436778380983726209316314780844309422196640001991890919420640870235263053512868602061798208000891647208794675782028688946427080043403866715358998018113726185173624272619463818286997813289567872)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [27009276309303088259075,122303824118887376862233382986037207056,28383378299914451188812756180553045908346255993787777836943926213315829852,165507709819497895106348268974884921465,33832327020620519869034866661990523,310726995665383607674380425,6302292201000083878999059855880712980533497402705042121049,6302292200999905456696606189602492895989402933794435932508,2476175087612057426159769198941,3464769509403299145077073551721377060756182424197088007921913843065190,1047162329732790011093661957971446166704311952166808334600027787031784062617500394655310586239,769322778442371271569409935254210558394280434073510286,422939670818188475147462175785381693973498296538360768840447467919,6302292200999905456696606189988788216980930986943238283665,769322778442371271569409935254210558394280433268203922,51628377710591225501285829138048319306198080798898846801240467,51628377710591225501291273655919054321612904442764200858526118,51628966284663177819246629209416640017939073839579188018717158,51628377710591225501291273655919450520454800603713102551097833,232516303749074537589016960413949480505729069338060298579564265240414156399103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 66711388454509976919795559628172451234832038247769520011414323412549226387366174468774000375373751845836713695921874721897299209656773494004651749835320647176361321226339967425084855620757844795142930634542085861910280850568160280391670344029457357763379127440346588792269170184699064489213671762364663422853257967489569013348132267584030756751104312330095429296545431074814295117186454054464478182492903612205351948780196975350094563800433242405212662381376929482021006022924646848876759477734044872471568037223191608105964209619007371203514878556433812225821832060063852456977177617896360475009864663455784153304960799119672772178463906250920258557316921093911311103943075963634071172588093407078726925177892099490613840019323810556352909422871682148045358686715231935985200738265099396902969194111286574276896748086549472724039746119975888112238600479230216947814418417273352339669619997449265432729353875082546366911398376709241502630113634374468064346459869309770818919178386878272794522036920107477821797490420700473432269442823033703375851598762391777992568278673319211981258965533953517101289052601904986409785646253245292706854490984804593172763212195619479462692006737653745949308321945017694650107709351951525088200960529341125499222861076306156436485009348051139211670844851882934248888625873009207389086268806436121275828162624699663795309294891583188168322247790100898403953223277046726553823829027546473461112568610675739915463438992239672605023472181284286456897639999436046114926082882778278178499298240169734824437845063864036364834407680843432735863365181714161392598752841760184596748162310454133721499936307968087049867515575101385540091377008660616014265117353363003250309087752316672385609738809578439249395569052515793695245694955006651716794365717979967050118554519336629279152663519460081606902598755653872732491401962006568651945193396224566151493202285445762798870527102667645431990436589020709415511018465421882222038337235258138624888622654558499634284528721791505489402612209088751714558405566191400724328455214816500711228171733529070600263193016344422155187376729402654832378938007570322845107334818554298800115411955690587166114469961463696310451405633374433894062457306518360997496435344123435442967563220835819199226956496324065015860000497037796168629824651679574273723708704634888404877315046017802406698790122106999770158291119211656557064149486623300588459522050476828795014663426824881714025074284213357229910981628009333012204818311143662643799896915326683125257329721458159972518902251826421856971463655646364845639357673384006751830002034529536496956210504062025330811780936940698700425247343019798912140973081018334851634115512614926883177013966998947713091020669708218388468755779443997336559606227732382995386938835647719561106952352133350932323692414905871256880019750616821315281959762533693182966057739729713574006924522846099395434711866361701851763898761442724992674480796613964648268730488036650631678616795197347536919902831328)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93911471977828524361500236237086249803989310677704]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 201 s9 8704 (Replay.Compact.unpack 201 8704 304327571705062912849997640515342393566882183737953868475202707024864819720932963403425974902092992794122308088691503883391687876290060432471440714242173839333295140084715605860413332313968376052796564121814148932025549916930240192949310297911067839679430189386194305429729952756441189272152789899638292060017052627480881514046708207520157658320725973634546570892502875686869484688074615173639643343659141177020967284356477369935480874794560431452218153734650136236602409521314023120255646203232859953055825862767194431471604275307666327281508210932337013997002210013315694169105494829762687477073403348036096229767280260924646665409113218580648156234629231092289394064681301699830816621675380445690274041190597869738696669139408962501443319689507917339851121302224825865307782478381908106532478961202263615836444864538158764367612335991688816812353921493840852415867773975781032106604801251319005937454814851662786135610785768112831327954278376257545115638911138307504624827479325700780322229901105062722363424579752873211810050001881839622963881025111255540727743740379172062116337632548389330589774776862274306487765604941455571199935114487683053946521)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520583504755677486722876100488638373422684493416391942078464 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8904
  rw [show get s10 8904 = 231584178501592337520583504755677486722876100488638373422684493416391942078464 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520583504755677486722876100488638373422684493416391942078464 : Nat).testBit i → i=29 ∨ i=44 ∨ i=52 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=180 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520583504755677486722876100488638373422684493416391942078464 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520583504755677486722876100488638373422684493416391942078464 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520583504755677486722876100488638373422684493416391942078464 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=52 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=180 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
