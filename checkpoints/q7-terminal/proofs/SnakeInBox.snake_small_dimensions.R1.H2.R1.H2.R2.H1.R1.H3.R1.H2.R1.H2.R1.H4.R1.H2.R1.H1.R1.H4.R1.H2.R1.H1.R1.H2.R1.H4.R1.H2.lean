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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 42333143965709)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 26939175854093) (.fork (leaf 44532435656719) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46732801122323)))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 117108257235091)) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 31338296188951) (leaf 48932092846103))) (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947))))) (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))) (.fork (.fork (leaf 8043618172539877081226) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 51129505521685)))))) (.fork (.fork (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 52229017165839) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 122608365609119)) (.fork (leaf 122606218076311) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470673))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 94019318472835) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627)))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95119098552483) (leaf 125905424130211)) (.fork (leaf 125905692565667) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 1368103) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 97318121824421) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 97318121824393) (leaf 128104984289447)) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128105521160357))))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128104984289417)) (.fork (leaf 128105521160329) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 90067113590792198824411146))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 97318390292645) (.fork (leaf 103915728511147) (leaf 130304007577771)))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (.fork (leaf 97318390243469) (leaf 130304007577765))))) (.fork (.fork (.fork (leaf 130304812916909) (leaf 130304007577741)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61026184060971)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026184060943) (leaf 61026049810447)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 131404458762415) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62125695688721) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225610018867) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437907)) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 29140480991253) (leaf 31339638464533))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 1499191)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 101717107957927) (leaf 100617327796375)))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))))) (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 66524279136309))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 136901614182553) (leaf 1531963)))) (.fork (.fork (leaf 33539064422427) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 105016045559979) (leaf 103916399583387))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 35738222026781)) (.fork (leaf 68723839311931) (.fork (leaf 33539064504349) (leaf 68723570860085)))))) (.fork (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 68723839311901))) (.fork (.fork (leaf 68723570810909) (leaf 139100906021037)) (.fork (leaf 7084401006900703232156) (.fork (leaf 9298023808194401697948) (leaf 9298023808193998979228))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356211743)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576082975) (leaf 69823216705583)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751483038) (leaf 35738356260913)))) (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (.fork (leaf 35738221944865) (leaf 70922862567473)))))) (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 125908377182341)))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 48933703852103)))))) (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (.fork (leaf 202) (leaf 7181295691)))) (.fork (.fork (leaf 6107521035) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921869))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59928551710733) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 8855446076609906966728)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 133605092925651)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 48933972254741) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (leaf 121510599237829))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 53332555816989)))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 139103053766869) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))))) (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 105785658228184424395685918) (leaf 105785658223678075989245982)) (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (.fork (leaf 9371954918370892693662) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332690018337) (.fork (leaf 53332689952801) (leaf 106390194929471084095537232)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 1859683) (leaf 63229100073059)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430971941) (leaf 57731139018789))) (.fork (.fork (leaf 59930162274341) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 57731273252903))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 68726792478821)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68726792429645))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 132507057873069)) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298226494919463764140) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 140203907735727) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856946225)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129856716849) (leaf 62129722695761))) (.fork (.fork (leaf 62129722695729) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419363505))) (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419314385) (.fork (leaf 8892402629997261095088) (leaf 114)))))) (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))))) (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283577)) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 141303956054201)))))) (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768189) (.fork (leaf 139105067049149) (leaf 141304224719037))))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304359002353) (.fork (leaf 141304358969585) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (leaf 3178761) (leaf 3326217)) (.fork (leaf 3244301) (.fork (leaf 3326223) (leaf 3457297)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3326231)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925))))) (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3490079)))) (.fork (.fork (leaf 3522847) (leaf 3178789)) (.fork (leaf 3326245) (.fork (leaf 3326247) (leaf 3244331)))))) (.fork (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3359031) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (leaf 3440955) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (.fork (leaf 3342661) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515)))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3178841)) (.fork (leaf 3342681) (.fork (leaf 3359067) (leaf 3277149))))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3342687)))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (.fork (leaf 3490145) (leaf 3514795)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3391851) (leaf 3457387)) (.fork (leaf 3309933) (.fork (leaf 3285391) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 647175)))))) (.fork (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 647179))))) (.fork (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 102264245534736) (leaf 13892714512)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 94568200896536)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))) (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 136350985551916)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 102266258800686)))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 136351925076026))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16643981391) (leaf 16644694136)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [6, 5, 23] (by decide)),⟨(m.upC 7 0 [6, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [15, 9, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 0 [23, 6, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.upC 26 1 [27, 24, 18] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨(m.upC 28 0 [29, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 29, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [38, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [44, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 5 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,9395605509,36243148806,37316890631,39464374280,39464439817,43759407114,39464570891,43759538188,28589718409230,81366276542479,81367350284304,151736094461969,81369497767954,151738241945619,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,433245435105305,362878838411290,433247582588955,433251877556252,59379265671199,59379802542112,340888606314529,340889143185442,393665701318691,464034445496356,393666775060517,464035519238182,94567933251623,94568470122536,376077273894953,376077810765866,393671070552107,499224186818604,19596021805,23354118190,27649085487,55572729905,57720213554,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,178140481753146,195732667797563,230917039886396,195734815412285,230919187501118,230921334984767,230917037920320,477242008440897,512426380529730,442056560644163,512428528144452,459649820430405,512430675628102,512426378563655,28725186632,24427991113,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,58794152016,63089119313,63089512530,63086891091,34536232497912903700565,178141553659990,169343313154135,239718501879896,239714204815449,459650896138330,486040249208923,459650894303324,486039175204957,521223547293790,450852653797471,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,56109797483,59867893869,64162861167,55570829425,208931102888050,208930563919987,477245766996084,490440443531381,477245765030006,490439906529399,472846644777080,490439904563321,543216462696570,208932176760955,204533591281788,208931637792893,490441517404286,486042933760127,486042931925120,490440980271233,490440978436226,481642737930371,34536448719079703908484,244119770468485,230925091967110,512434434576519,525629111111816,543221297156233,512434432610442,525628574109835,508035312357516,543222907768973,525628572143758,244120844341391,239722258862224,244120305373329,525630184984722,525629647851667,525629646016660,516831405510805,31947657366,33021399191,31409672344,31408623769,33021464730,31947067547,31946543260,31945494685,33020285086,33019236511,26576785568,22281818273,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,60940718255,56645750960,302267762492004626020765873,274910391472306,266113224183987,266113223659700,266113222611125,274909317206198,274909316681911,274909315633336,257312835670201,257312834621626,257308539654331,556419732115644,547622564827325,547622564303038,556418657849535,556418657325248,538822176313537,279308438048962,266113761120451,266113760596164,266113759547589,279307900653766,279307900129479,560817778692296,547623101763785,547623101239498,547623100190923,560817241297100,560817240772813,560817239724238,543220758712527,543216463745232,279309511921873,274910928015570,274910927491283,274910926442708,279308972953813,270508584964310,270504289997015,560818852565208,556420268658905,556420268134618,556420267086043,560818315170012,560818314645725,560818313597150,552017925607647,552013630640352,30507002302834934255472677865918691,379611858025047785011482853,25962752060549764298613802255945959,3723878398533908715133967536361,275657520292919820109484266,33946116849130403926253,295012731564574974149791983,2525699939344351588941450088689,25962752021863400147132925538177266,20122586814078138432868341228998918,27451673835331179581705,3367337155829698736959615799562,1851340786573205404646491160354512563736843,30506011840789485172599468301488396,311907879299243541086212366,23909610725211147211023,2416152849,4026765587,6174249236,10469216533,36780085527,38390698265,40538181915,44833149213,3490025759,4026896673,7248122147,11543089445,37853958439,38390829353,41612054827,45907022125,120960507810094,129756600832303,116561923903792,116561923379505,129756062912818,411266478346547,402469311058228,402469310533941,411265404080438,411265403556151,391706724319651455163306296,31289353326164871090489,33650536567599693697338,33650680691583862575419,394124871286943072905269564,33945864629959086248253,191337842970942,200133935993151,472847183614272,481643276636481,468448598135106,481643813507395,472846644646212,481642737668421,235322603573574,508035851194695,516831944216904,503637265715529,25962752060549764190503219527389515,2525699939344351588937154498892,25962752060549764262585005237047630,25962752079897299832976133247766864,101210296658,110874169683,86178107732,3179177518985515584926566912341,3050428136091370625695794991446,2476177510334501902959153615191,37635807919851809476955,379619974628471217820340573,93181881081063554290827707446968378520659747344736,305892768649057683332469090,111947714915,86177911141,110337102182,111947911527,102821106024,110876397929,25070326037989090763931326180462959,25475964284228668315065503156441458,461828554846805744978694516,461828554846755158853521782,696982701058644127668191337971973557457280,473913975381508598435877249,494455678061052546466845059,115708039556,2297839181240535331792960917893,22068380863841420033864592079065485,295012731600610359648588175,117296390357397353511685126152612004619517305622928,2139382855178826834701491671441,113021456786,116241895827,116243075477,3733781910583041524623104545175,301056917940763964056211865,24989077512599129068293972283920794,2416744296976998214624686018972,3793203039553154290014651683229,2060145021258005580073207730590,85080409585215455019622469322819801509,461828554846805749273661863,295010370147117758516138409,85080409585223917500413821525277938090,278084965896596592349352364,3050355591687630447788254073263,3060342529211794655077981491632,85080896343200216257398988732896514484,110339330485,2416750342639168027681126224311,102286266808,113023685049,102284235194,110874038715,2436495720376259463441191375292,297423793991242605182685629,28042366043830084112831,229723062631056051436032448,301057360662582140735721924,30550979072081988686279,26123706470962144219593,102284431818,3773395991840173693419877044683,696981374102783336584288512231770890441164,15416443854579744614076152982016461,110337495502,696979375635865440794415236090395668845008,1862087914042038434918423728594,66464969889521584183671066191439466966,478750269027835068952154583,484784271504135513069195737,102285480411,3819501137640591837,301050571450086497807700447,308304126367774272855937504,2525627403204806843238224007649,113022505442,3783299521305122794240196153827,20203548093857361500525246817014248,308303240906006947791933929,470287788290532664729211371,1812554594516146522516192956910,105505985007,470277161668759962972721648,67797605706495997883648211980384342516,301058836672367999631790581,301055294375075096216506872,1881890119114936044387171766777,27009186215327559356922,105505788411,3723877189608053071708579172861,461828407236833154376339966,2525699939196705578756392948223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1016968780534649531814690306621176407771905557081026821708679013323766935369058026407295137521589745319272520569604965544767840892864690336088658820511178463354677003684044277729840467517501571335742449663395009181063926243599669623598299421787447906070173155041979477318772150948995061341753912458680168617855675030098602310679518360980007803230135470370014011264883339180080318136007071704821038247547560374618078233526266019586262871979986685551001044436428284028212224380170464496189449458503298604727116074292912450743296120842702650086701319351551588713879169730199258834618452821074954778208386317130241918008900071336292387927831469384818296324861370832148965519583359908034702836070553473646344874842999349807284221188462057771644912062408376782750635267182041946360606903620377042595690052860982214673905418183804590244226130123323371195480755063887278325361408008182182678233388740053934826078020555442948539311474543747674070558711633732451780847633067476989485356127879464893130023374906016074266417135983076295388677230357682856015121823182958809489062176753240068910821817877780285937251154972904974010467780818406637246777800969168305922203647263914024462142639240348349959791597332431768934613351739418744100728872873939037674721936843553897493218992453251050321166485511400297224808415869944168969620434759932473967764121690732965183006614994060945642638087437393702651690019224601340466215188738712169843525895672654516050858745213780641168347031489220661084173626765448059117228762292777711801140092941675278468306042532764085527520385783616819158083233052441817356319437926594420166600097213168702021152146049142889019934850896870700139544855374112517905811041558802130380930445119411805141690315149932044238627876373179323018325408046910469119335604893787768682062046713353614622245208151070465232399480057045007524883399959460439216745625608843204776905695495619330738988911170119299177192758427940468369311354264338050452630035268754997307420676425015979252816145930593364513981590254705809464140576269551788972941392503309315781901586175623956153480369504264938509703515753344638209699977520442280787707477836912449741404691781311442384721896232823333213455880969054067636988131938432448356412129777934026016367377929875923568947213285392574236316650728863806010250102906020805177487886131156995802559883469176292153440826440738039779441420177665657214991267122424871479838499225956260716021319231246482139134666385247727194030434738660351981361394344981162787034622032884632305333057877573554117982300260806960822871658415105398073013821165235410850389484273214716070103067303547558419409089097541377560106360520251935455483832475902432106482819363472772601933294033325801248663234000206570311991744942784600465590027821177167631048097111778982302856806102817937420899987570731747228282146793966609713077959482392875309964457493785054377784306292476403014789471353172925969600939752411009794055189075904705785063348889756314763301997710164129246397323889625458764317826141529307023515115336844401186376224165743979520497905149061830051740551842882667808020103641143628160709591276753909479917195056017687975793149755074907200219575877046787580025029907998860286616027035942818341069618407789167505884792117916531392590360534362362732946832644797247886663017050702931991458720374010276714664585364391834263836680181623915425066628579825574719994200704361333618226854075148122318470197371402270501964179380768302853560122966351425127600042972068400323457628225199930525687602846542772869495532081642996577108799982351922799711148856778430644259760419427146144542077840152374908901760635579224357304799259906486287159595670337884252492511103146659665158212335474563762698249075556108737977360650419271500217933885607210184118053807293024954626630913646424024445438137021714539415897180880893959837125993676301203739060865227647075694525454533382641570583088991300470153295688066350459819126789463179076310749478887555317164678503032374093949250401260737518629427401139441720809621990445652985197105636390026277228892401616076536778481764934162207124016918279373782513705481911473590509955371977030117465075654495684173069663156252065780005839492263003269729015961620816563271392116001870010700377256596238902935579280066418654098168227037678312114618370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [111948763649,301056475002715806500065796,3050424501049752422387882791429,102286004743,3773395998924588214412358717960,37192671763905632932362,111950074379,4129922732009881355041239863820,3793203041324257920268678074893,102284038670,3773381483992414502928971338255,1743223907391919235605163545104,284130628156466261864092177,37634727005355653272082,114095002131,284125610047548079492993557,3723878399419406515654096589334,2357267556681259363553881133591,101211345432,46773449806549502104435078530350984275945695023645,2515715418195150098764623778336,2218609808767253543252852675105,2218609808767145331504047919650,696982703330274003277621201394617241899557,302259054529800367040696870,297430878405763610013012519,3050428136091370625695795515944,2357267557714277038278685790763,2436495720376259463441191572012,2466273982050450724810612576813,36749283289814641971760,302259202175839138057359922,308303240906033336071000627,696981374102783336584288512231770889916981,2495908377567178661045159596599,37192671561568915329593,696981371668389068341547113952125842887227,3763492480381408740881655829052,302266581756288516842918461,37488324078818037895746,37487819638276377055812,307100217846256132972483142,37193104116044647141963,3525793483219698919142050632268,23204007592449161808782309384983118,29856974740725743986936144111047248,3723878398533908730519077163603,28558900509164714133691707377095254,2357267558304590876233798455895,16877015031739133515244394089550424,1742383307444945351012292010467320556065377,308312391481982579375968866,4120019211105230444888229417571,2050233034920795848607724900973,301058836456188620449813103,2357267557714295065874019062385,14005995125503367480422283524937912939657597564,92085710050098572562214394371169535223889537176190,250274653576205597506572929,4594126867935236741,24989077542822864908519858592584326,3773395991840173693417729036935,313127431740630872017408650,70456386216624323759461067773664432779,3729382946277003919,111946928786,86177125011,372358007887384040822149781,43204940494870398008804077117526119063,18012829986470654568919876942697114,2050258427971232285393815507614,115170382495,94768239264,2436495720376259463445487063737,297423351269384840449135291,461828554846790351815905981,3367340786149004507199608328906,139588571568818932842967289077641563514381640798923,106577367916,24177890131257704209623073411109747,37635916008439206876024,23041411585044945912668983036089209,51629088884311928122957708315314445507157248945845812931236855,30992789678531565876414272769594360,30992789678531565930457468298040313,30830530399284500837729454481380346,30830520495764186554687255288386555,3119763659362643182765442077693,285332469561573088397005822,30506011840789780536657629967848447]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 521036139753596575973438281214516833640736787736111430547535510645680249418658736534607619173480814131493851659164554658970165626324459715871583805372377712151804121853140607170566395191257392219487716749838416681316016506627406411075022446002284284073856834846107050702301584772119812273322612571462441810098817042292995538217874153217592170703763129485414279251364086082423588389548039313159410879746727425901464806582939596919493347059504908641516205132905715176460133595691336156125285716999089787679510716580543959152023287457928430554563158226946663409092747289025910891422671024008977239277957031189901713912631934231734491544485208636471591930373607860236129406781039658096373974175895071384922218856047180099197923932793746549846301137531290429757926463932730420613152435678649488788049385912808005472839290481521698667058831890143493351894501008296949496522707383367345154999185126419914511998799414944479764826601360383814198081730245664643635650380301444549575686022998954348066301412584997122615600579022974696324949965775887274485698154720846849203768879660749858261981058559438587283600949998740137939485804595432564097929855953969265846143650145258387066681278465285406906059983316944317690906159330339560989399287610315579279458890050508107283185724321616150128756103029466863032606495667729795425163278982699926235266397158642071788516873287409708227013483904057151434689735803811895417861184975259199766620931957206845481230761143199541900370741621496858718571995104365971090666441502738843351598412515089470655063679848805699564097244962078759046268555056391506263384277792226173270406858657089736984030824572892604196532761571374983984432905221442253009964064170862523751072026938852535957345051778731363020461723036450391513857781727349466915548673001637128091598255316031124569986711016032013910985725841158801941922343885889737807716911540903707965230499646742205985161458271646819694798817061818114274079867116062054269430923542966745224490594084216497996260117231205478082978861292541813371151847343274717881228577693589045365131318553248652637357660789851989482173611191369367744706144841932654645866317507676643667395034047051114348078188111714257228646930815772793842013858172982970894098026568795862941387821173229427131445642317039566448731379366053930619145510044919242588406198238069713813131256362670108181376327373825854718270575630481428944269384977285487376659574910134633880663499575646044618061442678370018820756679287725274498486073162584679768307515659210472223564007846591076430170196940700886095107643223402991947260064594126774937008234446333550815297013163601598524667305970017511536364323537377570954191480656742386711559546275736936871172346491629523476521994945404690377650702363143752259111577052050848221545348666420437505357100056130250637170639262687059449784368990812839311971460725155670719499715782019003311979694715464953384868497241825436780950569168786326781470727048472502632573411589444980058755108082686551094878422051235922811881124764969020376635547131842301343777477773691680759933810837436743158113419042862623067227340)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011840789780536677421177148416,479948568225676996370371586,301058541254246842370397189,70452816175774495827795735522111001672,297423793991242607867565130,101210690635,114741616916614465504853168477511819004349599355996,479958604479581744309408862,70457359891139638563532955323616924769,110873777263,86177715312,696975387951878086046353748768250269406391,6302292206480938059111033064334520919229369877412847719665,115168023795,1127100279975727031215082469417508452439294,3773381483992360453135567295743,23204007592447390939370031166297344,1938453072505124126963317885607733932201217,696982703574227489305465605738508566009090,308312981777792938081490179,37635861965243678430469,461828407164757958756635914,302259497341767518455141643,301058836672297609680688396,4248764971648702732978275489037,3783299521304960605267365434639,114097165584,4209150892753042071183292896529,115168154898,3119720129029576518541408605460,37635771961429442106646,691534197451419366315262964140858274223386,4129879201086446822857483097371,195868859424670205243168028,3723877189608053071699988223261,101209380126,30830530399284500837703066202314015,3723878398533908688737902826785,116242879778,29856974740725743914825768682165540,459410555597551108461860136,28558900523671824005096054492927273,3763492480676610742045980366122,3060299007143878265344639767852,297422908529501641282131246,84566512944,28558900509164714133691705498047794,102283253043,3773352469772257303688145933620,2436495720376259463445486867765,115169989942,3773381488715303467134850045240,84567299386,379621450313938518376617275,5709671416650001142840271284790201343992960318,28558900509164714133691707108660543,23041728506161468258095874416710976,30506011840789780536692826153063745,2842457828299892150154004600131,85080734083956028483959120700346537285,3367345621852282965716307154246,285334240503053957112173895,285334240503053923020870984,295011403236850093464884553,25962752021863695313052498836362570,3169340499331282292443806963020,9367738247823555503598480029703544266689314613725429208399,250275687008068527623017808,250273620720460315686311254,25476756715774633251078380610819416,301050571432061101766022509,285334240503053957113156975,301058098658470069819184498,11106898246371316551941818084776370921585120638,1904776275735932691849838028894311521681193569798626095090299315395628093112489471]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 490285460689096503330762829380255545462255559808972870951735444181555959445376077551683162426095697315010740747138378610600648344767609790013260097898668025970416068261018343742896012003968464598233289635991707779925181043621896506494901090110660433831141328920753365281469560312471296744230171359209907748357861328506935040367156405450923568684453496543636972982479391995185367202979355759631803938406231146102074997157705518519993465442595815497925396252773489384150732914098007766257081584146498278517528958551999236821399862443239437199214491737104346199015378854729873855695125002926621239117466228535725174911417908859992014130883461915769908456721461038522722200303305176034067284915548921540951971650843641643961590180800702703215742056680922612029819298699122787018156972558163671849600185043123916242044061186726584937656666620703632132871508075360781683980291455164161964062287862868035481367470389879241272130426031926138289628487807017453758737703417967095967433378826090158964228893260749848153527410913492242941150355211166447681839298130625827069924221867630846024537466380256981999201075629689932469014976188974936242172384277683323999146055206012118547396378189198510408701533873904630730303941903991554477013775763575039938071668079699615664760724800479406771858880350987558653181255503399082033632943375247294667123168047137417134077039143779206410716709287784877618880086060196706674041968197439497438294391646177630851266460298683233302335826827175635724279079601969177674367668994370199772879988800441210551553814133012194408434483813410544445872083574588769800913056027662011674667453149336561565611551281972155447217581771870836687150269365381190231253253751025750480424644768118148717167630661457360489232679642180656425288182273122349742127792331475722582139839804428169017638418153496825740701242833077762509521525934585096463418516337439269945491771517434686391134929669490881654221157347080010732417229487937598233599880488413477837458485337873970053788997736946594001966441762328729081195508074645627325669298148724275042715089804882785354391730318097620479147057305095649720364987137430322058018235423376446461447067245349891205558628217598731476597821312683938136439112770691818121253172225209395867351163873192002333393362762924341897631294106583210061522279673762580055956828859997230852017677283031590161022727533887373036026346202346809298217528748012494072008396900211998830241311399254278750252284486653944810248728938481322168500003413174034557024679528766460032755094629306990460527917221055780466302286675505233099070136644107704630800271478524703006183723905411779102877948066868528291924501342564308654633211781753131830807059957229037661591958899141516657987727547657683237984473000571450345088063473631315980105130216804858034820721895237174209635721992315675841064136439221784309744133254733412790252282069364869656642497638338024948715072813301344040047984344917122740189661573513403684527008779297842747532521792499364686179950310385241458413091430066389010446594432677050386344478175449765446320617036003847316170577750544977838443202641922680)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962752060549764298615999131325957,25962752060549764298616000473765383,2436488466673677724694029637128,25962752060549764298615999131784713,64282597946398415394968387624607067633114678251100518245897753,253892933046530587658666959617190630969,3783299521305122734857977960054,102821303940,696982703330828645146361929322973008729736,2050237874164552062214156588690,6302376021042880159753821469702521058597212468316359005926,3783299521305122770042350048999,3763492480381408725488492254953,2466271570988042082564615313130,3169340499331282296842927216364,25962752089563983969367094224262894,213351479155282403686396023352931915510,25962752021863695313034906650449655,3763492480381300654491941312249,2050237874164552062214156883706,30506011840789780536712618435155707,162184964378319173067663356096038967036,3763492480381408776077034002173,30551104963943677269763,3109852885197285618142229108484,67798417171261757632956485501488142088,257527470516024240295745289,30551249347444802000650,3050424501787622185336264857355,28383230020210795016246443042174347345714713042164768510608105684572477241,232516966316748513859379246784246972507264641012285437592822004328901127345987,2476177510334501825987165657004,28383000832687533531826361236806387967115638918397946108849709059964573634,6302292206480938026441931105375950087179744056116396332997,40640947211684173507848926789386732232330461463558664985842695619721336789,3729382960772814809,1904762704804254827946053350007742653261361275596243050978097595777642183904892901,1904765418681346327544383589952703794428830304916052897203690560174134595553236988,249913038296752521422437974749383268351]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 492169689899506111704296407292881847289840532925844595072475790167318651814178964675395557058316971309361876110743537367943336715873712088569541110932650907088713997081436532773896016156962722692696889987420627826607761500767972685324326189530126341031028968979690831932956009335762929088535616115546862782193697781716217096023279888961617670274173256525894406911462697714759545702997534518926672891690025534740174563546675404946005783537261790724080340659332017669376991446692464026888286407829316757100878898037373722018480116046484311270867795744426858658018793861335358308218125745480934158489081295597141326641396857844877975818528929615794219369675641795278190868179303313862389644913575253883807939416563563778738342214589065724891913152066196288142146536807804385528123484132875162840465595805220924211613550733383864511983732072998643433647454567864675075995470238047388799246705661947829212689411242114031640755944841870085120562838684024310028943764674700559604453747207812066088825732926503044949514898764336103504817856243617572808671435614261110482613630735821194156163266662716112397716386729730465584267982144027172481092654075124987692396080603294604757777999691751812933338369288560059591318139417717363321612201915283409269779632183185728877086635815462056579834213041383089867456472673954420568009375971655574396482457524177072583416332032640419097988256385853663449321090434646197661564814891269123820144759714616689178555391865124804389267404033886567299238807827516748336805578119777932553242655330268392429803684712489404643582766424485007771912808686477533924723597132374250192494993964526768157012663174925378829305612746487662842047705450857187040389929960891483214526053665191105690428587875091289636284880806941437652488965990144528113454794071359723381959457203055166299415642886372644993021728593600663081810967764169258830355752504315082960190696696794392043181241606835143649956184675170454741402128970727390016649898445273114023300837452280800415102189563868360636048244090738182461657154275009014385919166949297276162614994857928738102927691912981350456862408914043927241483456504923662146048175992261028209555704911451525807595747896956515733448885189956114157055048882104091265003203436871367865899341919199662050998410846483356417809443262236407521614981502556004257674072755690962431948068564810330988353232606516218041195756568975034121326157789166147668066431985792400903040230987146316467797668728914890618839077989482516930433768233752303239642203019710055952212461105096657664900263731794673801989040810043244410134039318340412393231713347337640384575692915871497554421319200282666678415670586258289562536596525370496102604457428406375772181217559814867696795320086387121419823004521570887605761525315266429053412249818215100737462141365372648756001044211487726596065332202228154929708923978772799755518620236186193600404707078938540303204796)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [114094020811,113020541206,86176995607,110873254245,86177192294,302259202175839141010151857,2218638823577400055165887617474,253900692985116129179113924,2476107384224474260752938899909,51629137924169235831368506680947262355111798018994737611971016,305885979634683029876971977,696982702843971547809695795325185538791887,241814238730091270764698064,461828554846790343225612753,249922448552422044946299815446302038485,1822468994867658184605565196758,4169536812676645655884194388440,3179184781248341435964895009241,2436488466673677744486849550810,372366714822651027402136027,6302292206480938026441931186634366906869234895482627463644,6302292206480938026441931105375930737283044468948114250214,116241766887,29856974740725743914863152077511144,30506011840787714231125196656089577,5397335743342004957008384139956039195459459562,760352449176601682012667509690003125430771601497201136,232516856225834275140445639064902753006328739782006844487898723806978054724095]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1958311590401086017545854262896680003378994660568858915381272878623392761961408698252886166163650147980524676902994330005255087672103180388520158755723531845434607576259048892103570119772149737227225612076976631473106078745142634972913183687449230204990800516878874134404129105292983837070229699245576238726313255126184897386763936329449453285618912191663615483173899774846945054797880834784186354910304931445834303469979356984399737348765185150877405355264746719839352277758754589698465984535720303303925054778035160657075951192600132864906612099531931279908239253757128008433198635107993926259207223595904409416089954864146721516801805293199189731794279946015107986105145653781288455304199661719796317122577857487360123634129203636605562535793720065798617134057555650828609027149750493501052366873723118256322294031124299929146013001249458901974011608759462155826782350042997326282633114116137017756974818556076345539626679636703827016185581254261895909452743118666980470727476425830468143542701762090072926669244712288413571638852803089109031121614365764655936068401599529632461632745629263814747405903586178723957976500980214181685156252408062880762249796569420796604201706206074327765401262972925121664075341047889854304313569426547234371600016834567909823081952041319195208109099579653505518132557407979902060217368249842542452760300784693823111557700829658760255659047624224064839904319612663997000222447234399324071289395570509115297837483367920331268726169175082004553817001962806427095416449885994960524920092784507876921487176787972419937272717712069165935264970580497222664138907459326157349699984270681051687342169891751328094492617479233836751040521618406993686093917641024905361665939009120740240383517822146795055696554760089714050931725570888601848531598374056941987870177839444439277318153967773995199645972736892383281730157228165126977554541753277463211019886894364119471270030186464020995019430841333466681385696183930107666445628455792380800699774550684067192044519261223433060646733302035241033211516631054100737223077886259328032420825744188619101294470562000190237562092368567969230597267752676467255179614371313796171266017876223070557870515234881448160628577427711500045487256245111767966583543526264535425762504135923657735374328577601193662443254263744005017759197581158606485194971196610731310080933654907218267178302500896063923908205777401468958804572981210814394119487528949342959587593164151335971813057785721143714310289138890102521492077581861778802627867053727826990678901828423809490688850327632531611204732182993073721824541468116310491239511728627138236811454742873163184685229051833975470958583802652426920038185854312869323703288320654692807109913837767230026928675063904398397897659068857698853122006352432362183542572844896164199531446019813529864408683884968249291541777176028299693445294317824012097977582116)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36749283289818937465401,85080896313544063617944993504364599895,67797605706496000835523644320311876237,305895129976429694563031716,3464769506390290398902472146891758301028046296778045158208878062508736,28383405307589187858370918904022364147654684733983471626420133483564931780,34831632655246777522886,3050424501049698372594478258888,111949290185,3733767407458171298338078071498,696981374102783355927101626065837685217996,83086648750900355681845256572353125070,189424401348636873194902144500269456084,301057360662648111433390805,23204334447303388507430738125691607,3733733552221550857218802981592,84415795448678549124482310457865509594,3723878399124258614864468777693,70456386216624325530816945786311744225,9317956058027188911068416241286539404453251273538647956197,32470161148251430591207,99063208680,696973397761173752458366480077895551163114,84415795448678549124518348053125012205,454574999821002989960436463,379620269776376397172644592,1747775316915505365225059051482657567087351,36602447773617727249147,304682956502802060767795965,275668146031837441188993791,3783299521304906568672933288704,26043881735241000870702729293339399,85080896283817780883480220993607146248,696971400267890731298734947268478200388363,696981374102783361978372380764608531012365,116241963790,3723878398533872701733869460239,114096773904,2436495720376259463439580764946,2436495720228595412469614746387,23909826915584906828565,37487134778853996600089,33649779844097590303515,36601258895891119217437,20284846164662158320711406885870368,163513542920994511764422228051204250401,696982703574217576106217593362919740906276,23909718829193849740070,166172485690399667443894345174160055081,34684040540910610684715,232516856104539201121370910156170038327454933925832436718639215351696383187758,33059484033738884520752,288967363785980987213880114,1904778086644015801922890323941455129220754239054573242224244780718330922769750838,4540129834176256824,23909772878986988362553,32321614270791040506683,3783299521305050712447506160444,696981373615698460698393135481845781011262,2436525943521749829172438080319,3724005336778040008708384889664,2436488466673677744489534004033,37191554706249825000259,34240472037204135484229,102822353735,3793203037191682791817545259848,3773395996563116707419159272265,32026394321216353147723,37486702611429177891661,301050571432061103376735054,470287197922664710911761232,459410703171527897864084306,3723878398533872701722326571859,25962752021863695313052498836495188,30506011840789780536690616122514261,33060384698677232180055,270826834600862953365216088,3464762923568592079968513691203548640238176174102579542286754210814809,422945697007586746081098858082298412463530771573499136590704712539,422945697007586747542600495413201330667215604289782156246637255516,3464771153100419091149797223396729424109254647096577780169494842219357,3464771153100419091147603543644037708606681414961358516789375486827358,3464771153100419079174982130629281002682095265349568019767976094767967,3464771152899429223999339075077867073377277915299603146415352302181216,3464748115835626727114748905509311270470208156997484276297265421654881,1047163324440119487231724579340713582318917170863742429049161807902450554291774830240011819874,422945898438803625533627923734447928513976717864605436717229316963,422940876193427025596837218335272844924156026932311315027573250916,422942884865967385019773875598740844982282602819086565084857539429,422939670965385880436945085544836174936679351636251348413394623334,3464762924171316467169030448851351733018543624060969661418550946863975,3464731657776627792386271647565715640531082565989124463129172005264232,422943085953947176261942351686676811110649961385759322256404552555,3464762923568592079976186976229290319530858940351641599077866026212205,3763492480381408751883483224943,32174472690159777061744,32174472690159508331377,32173968282603196324722,32174472685761461820275,27451601799733551111028,34535655966782998518645,34535439789602838223734,34535655962384952007543,31583672463447323908984,29517529023204852636537,30107896891158669958010,36750039967126250625915,308303831273912288226483070,360275538129065881879255935,360268454363168795297651584,423142632912737697581177729,336094070185619924984601474,319167042423477278177631107,319167042423459685991586692,423142632912737698656754565,423142632894712303955417990,423138205676134613663030151,285340291935918021595536264,308303831273901293110205321,324003336069786156507732874,454574999821002981101968267,297422908529495076428684172,308303240906033340366494605,279289906697023172663090062,3723878398533908715125376588687,3763491271455481050856539724688,3723878398533908730530352503697,696981374102595161235098419262847787506578,493256788495342665231178643,493257378863210619048631188,4090301392622498481251604568982,4209143638755366494641562393496,115168222105,4129915476241102157048018443163,113023032220,116242488221,475112864947218479671548831,475123491568991181428038561,106578025378,484794307758040261008235428,489619974782594029768022950,489630601404366731524512680,109799250857,109798792106,109798988715,109799709612,422941679662461129174889641403927858295317119982800154691984333741,422941679662461129174889641403927858295307448576243237658586684334,422941679662461129174889641403927858295290523614768632850140797871,422941679662461129174889641403927858364642971108601064715509996464,422941679662461129174889641403927858295266338014610423384828648369,422941679662461129174889641403927858295300195021325549883538447282,422941679662461129174889641403927858295302612872964779141887859635,422941679662461129174889641403928020683340922207662709488678247348,422941679662461129174889641403927858295266338014610423384828517301,422941679662461129174889641403927858295292941466407862108490210230,422941679662461129174889641403927858295266340080861952217648634807,3464738239794881570200695942380980339279922512098982271846244638694328,3464738240598497753810674057375756081103181769823081661104463125846969,3464771151894847711125759863415878797369153392150000694412669789051835,3464738239794881570200695942380977015155128908175641753772544481565628,3464738239794881570200696076201789071759853762307152690401705099959229,422941679662461129174889641403927858295266342589619146242147654590,3464761278867503783889506933600783453266123488481251975245714649160639,3464767860885733068713675553477513682668143424260417788023684742421440,422941679662461129174889641403928101812979336814344405277683391425,3464738239794881570200695942380977015155208136338156018110138025778114,30255578934535570725827,34682797512225863113668,4863953572553268167,4863988756925357002,51628377710591225501285829138211004528704401068764139638135757,51628377710591225501258599237940974515517045369332798313110480,51628377710591225501285829138048626409631416308866171311922131,301056326636048318546353109,295011403236843491831716822,3464731657776210890739605194920407398567839355151811768013505380129751,522736861222880464553241431856947595975641,1822460533715320677875036232666,28383135670273902713889389901127871746256565788263089913523252939050621915,3464721778320697911759122532785217577946724949346805083917227259763679,422940876193427025596837218335272845033121346757456301060539718628,285340734711818994744171493,3464721782338263710746141221852790294592286239635475085390716358007783,388084079742198385351597032,30506962616218127946426125511302122,2476148492572930182314990345195,15603912434870417850074006688097917113081670731043492320358630315583563358116888091631,2525695107773648276458404781040,1047163324318717497426732377431655179072960625116924221869779006041091354909174892196355021810,1904778990607145312579746094237652523006130826401697022173605207352622429749812211,127827554252944273343716379314051877352998647275221966115799522453581965614061369074555892,3733781919733761615448401386485,34240472021809630518263,3464738239794538255279850867185770999243041992311803942695471749700600,26043881732822558899625518589287417,308312981777792936201657338,34240327906621554662396,3179136414621700494063995329533,252573927969500865507000674673435220991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 563822530982225737264766636064458674279580126414173207613362646667364700230288125452756578256430485446141242561076204784542945391529027420565199082108787600465312843025209527823971054510560456623311431491092045977615657845346788700872430701686010934799693408563001087767488570206982775627369495612619187093493797805213662110623572552875309150879619683412543590761360116447492683532544539391161542785620183114705632043117916275543681777333390318334413761638414488592713371190176210545927004853079207961418859730632125942334249872512302649396520828609255660607346264575991370947915903444211165664503835117185459084508508171492404119854814572893670875301577130816174592506597880464876969699649376581197626726959806277309746929759014888605886517289222523977461789637080288779410840438233468170444479672719382552427397744498718430290564714748757429858017161430798877758989891891550347291800810215528705115568570702553951699514599621609483410287965231410866267563256731586465835985982313491375587574018929378757825431133385268445663180109192245342614427087857616290031072350878374667029698204559041040432551094363171874487317956912996129117469095867446846337698188405092750645309219763178124318267993219920916238550718996350257219217712216448456022334641083039653618501850055298967030462451782789824736475309468551565289621322312344359166673165708242156922086727100463387718968504504511336197603098836134895656237199522494770446280942213359888583688295217749451591163984167952771298641937689583148222266463117805327041879751157191706417370872313500201496389115431244828742227937841029070439931579231321892842807661996320381781561965039849938599775544999513522614335456298989048781968275540255679416422600866744215279302470625504580860950089640159702605692868608468880448294880692124736104333473775257715380670001146904499990610850486207159251003671014650510884417468760379561953455457175237917928600012948054737416283596189485675381903568140917246976109413305733819020478214288630494246066510983673144712344009728463720976730874390624108624105966229706972836238297371684005028650866302805659692450843927185744348332610165582481199448216486796329085291916516022013553990376684503632124309921527330552633308971852613043863205504389361226387500487594209493274903832274556030903057132805218404944533310298942190210230580169708586078606949167550871110600530538939674083655938657167731219648195827681420294696176489477375995115099064116805196638506121250954525700684689350303886837591910505651839930663569379326887221384294043683748329082310223126631630001715663655913206502833283300111714163176820710172512648121057306877139552325090064144282050050663739367026194325910930713178737911420664736047509672524566704560757650588077884076205924521125450668968395716873791080067292613325867641353943732438116427325356195471425399427307215546412836640615713378926559036642307306885092685246437499339359652739382005002858492265884866951973257912106009976049886227525592249792136709198881363131714826245483124052935307497810833839300265716578387759395799075511285017437714984211668531994874852735733472448646985764905949432110618173900523371332399848977201611595004074009369070365090932634554439027653163129933757589774194648734854399543418985390562731153411142386101609674644672922753373343510074356190536863640362479209135611318770738825782563095637533510690027043849702274968674425896892531575193121881367320698003432348130390035950254001266244687657814662912589889776383370731482011792732451866347623357800709194466192988811487227142398761389046240999867449426466190467212301390252393936734673739361200114650363108395532)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30831778316589461103425851427265536,1904759990927122888427722384082133404433694566457168782504745487124111308523838465,270825064199759061132024835,2525699944067294602927847087108,302267467019816075650636807,27156778182317086841865,2060145022143431263619228376074,5709682305021128525822782831440113041165556750,35569592490168375712784,232514868320686801664279124362773460780835585206171517124816281388556579937298,2476164203885642158507327036435,25962752089563983969364895201008660,156865455810927641108337172640423877655,2525624985795799388758018595866,222467293797830252358310941,222468326869545981184351263,422939670205163319306444309322088882627883680045220574023803378720,210375525889509088450845729,308312391481982578569747491,127827554252944273343716379314051950912784608837887167315807709348659447250625507573537829,2773168248785530329362929949734,2436525944407211570107343936552,264782796933714012697238570,308303831273901288814615595,2436488466673677744489534299182,411048357058066173695499312,270826835087190140470205490,696981374102783355927101626065837685742643,23041778053986332737620788963056692,277154422952952319775224271699651992632,373576969906822835255123001,277153449070441320806481346283101101116,3060342538067312729345789697085,30845766654107052022846,277153449228916991009379161167478529088,2416745504574418062178744147009,279289906678997778231401543,36601637270827585772617,36601709328421623700555,37191933081186291555405,32173968282603196488782,5174273840196140618334971227265175119138004047,82955902032,3060299007143878265346250644561,36306615475246240865363,285334240448990937893739605,4090308651047897095818109197398,32616654085183168978007,305890702469599640033041496,25476925075615843523729095710907481,127827250621994300429366049279400118864903780589397929342064022506711263207298058171620442,3109858921414632362678089489499,2337514919485481402737951382620,26043881727984345999176293940337762,3050424501049698372588841573477,26043881727981984815934859117730923,4549874753373461475668332866597104210155805807,4040787420632753455921579236466,1125473186273193690495435806302118689965776031868656758,9219876341950002712538610774481967670696676635023635520633,117291216067217618419757989511375169434893341105293,28383378327897068621634269386441214108250500507398092010437199673697410191,3733781917667456045622029196432,3464731657776529706688268928875818598167572661938211752291882593328273,2069121502376488532258625379062502541663380,140913016020254863531525712509391084697,422941478917823202656249922789650260210427651431166235643818712219,2436553755900015493231129435292,1822468997229237788991648177309,2297837972314715717163786214560,85080896432399607344587011642351164578,422939670965385872398284650470431314972166199293672163018925841571,45677323562231731524274072920384882694458347560100,232516635208207957304938166665385675559828471651295004604242732138510521638054,17039685887048791119097532441885587752400952489,2139382855178700727314318662826,37045314008291889781932,2436495720228595432264582241453,1904761800730926574783346403712296296721204302552473980875727623422030244641414323,2297896001934901052658784935092,295012731672674566862412981,29856974723800044570495395249560758,32911838036754411625656,3464731657776210890739605194920405404482456762534182367215547944180921,25475914766627096899847911732518074,295010370201160965587344571,1904769037846931837075074992589430127286806778136407949521511078242628740959870140,232514868253286933991771981129068943122901859487507883641187493861682882452675,297428516934256610371116228,37487080986365644446939,28383310919801271020306668190156013408288860110127623219333606723738836189,232513542969675729224616796143212040760784678746871939566769701422367626927327,28383000808003960835730606177396477056046903922498841893208537330898345186,27452052210267646139620,36455018197933184130278,51628941764737447369729307731934024064230947523857534845623528,27451889966313866501354,34831632655242214120684,275662537915365662125956333,2436495720228595419067758451957,168831266131175541692867213699493436668,277154422952952319775224271699652517137,27009258248725089688851,28383297434891423773023155287945243046090435500897058515621498121098272024,230931840426270136929819933,28189921929233952087327,696982703574217583366856150855794340371744,696982703574217583366856150860193460919585,10304662541236600580203819610643747,2357267556533577324573147831588,28383418777689895946883267467499847788846858759185162593947892760036941093,46773628212527706754082531005969578700744889146663,2218613433034261641730739707181,286547741313379242513243445,15603927253544184098773597550898612198721311715110464400975833848890407024124492684599,295010370201167567220514104,3119763651097492908273138933049,696979375635865440794415236090394057907514,1372184672503469469728330842999769879420219,628608254103506612568437919512816461300472569293975172124856491328,2476144860924882312057794305349,696981374102832883207163850541287111138638,114321721037147482059984202967483030863,3109856503562993133419739553104,10225193418219527299371861103900852836386578946086748233060,28042438110221288938854,3549179592655150440,275661210506397087335587178,27156489905753658498413,4120019202840044132796371836270,3060342529211758617482721500527,2476166622032429292946103639409,25962752021863400093072132722433394,210378477368560881979759987,1904774466815997451062368148718360766383619870747548440788214336762976603223268727,207956493658659112690785656,168822178809387606603971444087015480698,3464721782740194408179614420710533193295220762817957619519260415925627,25962752079892577412441265270201725,631625222361400860412625312357989239627134,422939670965373899776871635713725390386021423206453600136232607103,1904761801062291294081046012658488500699264220682278016544006928150229119618948480,295009779833293012843765121,696981374102783355926363648201103472467330,85080734113695610434880810926968806788,85080734133492979066594167933251493258,2003698232086028091747653624291021519003020,34682725476627695345037,85080734113695610434880810926969331088,2268172147088005049414071229844,259947093583189105867267478,1904769037846931848594209838883470697684023564092223502045865094397919700840258967,2436561009897618968197820128665,2832589366833873467463518592410,30992789678531565876414268742540699,123626479682905264308842688850356739486,3050424501049752422387882270111,696981373615817302942164531988236096937377,2693894148418124077380078542244,232514426474104413463831248148524675150038577550184537420088819984105170967975,34481304692310739782954165007097257,301058541308287839143501227,1904778085208385135590489394959448264478427015625025567331758347179138749790330285,229723062631075845329591726,301050571432054504695733679,46773494435282431077162269135135054836240686587314,2436487257009826217531498339764,3464721782338263722719859251804504989974998514818883377866033658240438,3892234614885201898028365323704,102820191673,4143813095423581626,461828407020607583086943675,301057360770741099560050108,696975390548056228293004827296912768933312,28383337874810419378043520695622805157734300199492166038593730235031526854,422939670965385879340818857546658986283915727099039083671445216711,4050661917871631396599383662025,3050424501049698372587767832010,18243686561005654557808087485114705637470838223,388084079850297963568537040,696981372966780223431342817348940668378580,640637270203977645069130219266612767687514929772904172047425233691329861250913014233361996510376770739675,3423140386208718301,37193104124837518548447,304682366206947704148237793,304682365954746121257393635,32617194547928806301156,23041728536384761700718761183354341,188758245887610907264672341348112571879,3763488853161210035830299434473,1904771751724090754641427125528061010311566100875775164328740672224267812641611246,3464762924171193846565635044531784424866112150048405664955301524053487,31288920883831541243377,3464771153100419091147603543644037708201013415847696542226032075120114,23204334450932379557535878146891252,23909772878988867476981,493260478438632557954407927,34241282748907394604537,696982703330798934589699265315005591985658,67798741600669224645452894423341997564,3763492480381408725489834434045,27599554059083795340799]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 199946553934215576486136295014452825856059877158096567970536948593871993609835548481079450798677045769968204164657866723597837798357998430434325286323762709870506767245920442439519280660278983657649652681065393547426832975189972643308754999481169406926228307471556912797468484323973029909756278483227081016429033223475232357392129837541427411236976441268186753038442229850933606322810417536643929436938220319237705286694137272133338635748749017229918821486373501257414852440573254624217873633057799682006876775381099282120529082186777460035894787881999397396269629718291869898448160864790416129385146234799733796950103808271211494255365325661652194568763302464345335719053554069221077295466556127105489175950677523916997117264616884382953898766363291873046163364214350155581275690989677987203321859911610607937051504198624623052919624714129777824975291737699094548010626737025132003147120745158147699021020789277078582966257174638616234459113833313568611221751131126368688508110874397980381507960846992315227710850181375268921734919823001397477746556287827123300943728433050192954316763226241610680253056445083569028592645293387789398749999073690254847233743951469331857911904770455263900144447362463203447099152919857304067143995140406576489654314960558552788899368716040894755531361438907025066228781946772251908377189811522748537877823714828304565072641936997422417206993484814630386236258590962306571576142546756044184861743683174409363527130226735794689609652868643847577762655586767160427095007116211660215914456998535907709358954200188069953946071782866581449871957138243233263831896864851978280602283925239332597901743313838175466916860001288018739545708750918114963832352939017134265915557650770296724209092560979068262988088838331539292385198698926750160063928184069085385514939402331506202497395315229853126789509947833334202018783672991360393705955244914153798375637057865219329292292865568694240096883360704611874401443087546085436072480531637507634626082556995434142276309481061611087300076904262255745008800638756055307730823630737988078933402014649137485432563700399586593989087419933449327950524589881463544972565268375276111408778878037385836086163230099909047880438619688062663303542611792179278863497196718634749139093331516218793529177520910568503837089973832557750205890731477406952643403716075293644580032379502167909711895154648399943153740331822036575985359484966499436146081586838885997057361004096962137693716496258643160481565612876722464602301816094664552860615165757393063283182306952281071334979863749649839921342950698613785942534170367631084126596505111861447801979628094919611003619995865278165014751537222701215564628512812621664000701461014154782097986403523333332679848543597832517549443546757744587681995732333673101091796511978729083158223194731594473091244995509958644650656856662654598557087748673524834996689048860128732224685750374217196169499068302846450604605080333442816413439068909363312094732043254783645739116356546302584713497402890557347985124550748024723141488962408161357635697513841509136882772423227456996492087130763366229460827563389323230061020573680941155451562383064471815397788386587538845644659102443452872566767794450298619966584285795209572645023331701497612095426273591882160284969536489731457014848161368825774183801704226791294916222480009679696552336306439922453108492665205687050627326357060387042391405659621530108332515560082681332495560916817469309053674050110982534752298690687433565949992082047129507874474075047082094656297968986786590662728130090237851734812277220820982246976292876259627458074366985525326798600523831731812383881827525067135578412313710712420496069800)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3723877189608053051911195860481,34535439789602838322692,85080409446566169586263853060223278599,224882634734066326877937160,295009779797257610433043978,85080895838114635599865756829499792908,33059303711606328696334,24989127097901136677734560738090511,301058836456188616423284240,84415795567505076860223833260879027730,295010812923025336249753107,3773352469772257303688146198036,3050435381382074904257051631214,696941492232277942986023552320022304398960,36749337333015270104689,696981374102783336583550101968689448754802,32617194543530491059827,4080405121582948001592711847550,2456268905473147156973986946829,51628377710591225501269495584436530292437224884256604163055411,3464721778320697911757295343495453398031858206872736403523448821686069,3763492480381156539303864475446,44214974365898902536844484252674918008472383725368,2297896000754165316753297776441,308303093242002159461769018,297423351251352848142475067,4120019202840080170391631830844,232516304045719527008376365061504002026791250853196380037598940817640079138622,1904770847981857563710861081372694388178541213499665957528235457989395606867451711,3050387024349290319090063023936,3050387024349290319090063155010,37635789863667294773062,43204940494870398008804077116720979784,297428369414349415783276362,2416724952687964710671736807243,28558890586300848794977315641630541,297423794045288006176939854,302264220284781517201022813,28383081748735063757205884196187861645415009134510255859154588641453318003,244588336937372382973137612716209872794,29856974723799453842295492119535515,238184952586128548187152309,422945496753332415170630424358461145434451058039995023781989883866,388084079850313365321621468,31584627239762734587869,37487819466748268158943,31288416254140858671072,212694653870081251430629978591428780001,25680714304861597835235,422944692891991435252217893648769152273252483588753105049239855077,3464762922363118809600146468585870943018646543376924653332056182267881,20852822964247396924877779189243884,2436525943521749829172438278125,28383337879747938170946462857171051423934978075853139555400407092405641201,302267762492004611255803890,615300976753017211059428764651775691268084,28383405286198632949386098892808574853629913753693170627810741247313616886,4413800345921789947,256318840042486368486105084,127827554208472873297973593955423974197874671503529117115983451434075962373617341455835135]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 97831141137992675718594487346617702247394456196830254209404417867252610699827125871059284007082040280093147737671992490826407910989109347676089080120717402893182399623364200166039745202830767253425193276420351079563911425790591922603547871151670843171691202478623218562717235770939598885434104920701944798204912560985336168383866831612343802742928548963796579615477126677319997700078059280429417966128714698869711916194288806440360326650541039263255508190074480859979386834374089539342402326850567183570557288932403048942798650501906065322518443563317375047446795757184093301230062679509336404900913896342984790612015404043571527635946439356881360513216916002576441225011685560900121115614101698072791470600899102700935944124786169411018242369464504397931369767582776601581653190187351285937212929169267350502858204932205069813595097071699428080325641987724833008600915746195416215860092451176264900235806106232326932745738690301819145552698487562900093316579055243828732360124077103383787888432917636545181461007640848637265769677002802180883708000311731662402067720258758355158065164613927686425644676454177155069561618029726255803449294212879446045972693926127729903384791209715642834799469851107388114026303414212089781826766306740446946982806247648976939090811346966221385669222526336152187923973622895189652883597666536302272690572601524444185716657927313599461838985333635244701685719968751552382694465814380859161213261813348216707722537376680746796541306476947685285212842231376615195454566715307766425248067872325435836684708937729985035177953053991116189445388070961420331997403547786122275483900659676173640802096525325292277698893894670926818516535645545601304258915068645547288524228321161471793153521206985109573098747249211360188697429588996145173841463073369159362028462509776726086450647146688461135281121843699683188083817459827345715152695673430096063711691442914610776213034006728364882339709112878506837632151819258724669406714986997631888784216431379834676684004169762894499212564751796157530446148085709935864404813011309113471869362403831619282708914517632619979219023178076212971662026581204784099396171424031169796603849818766071000010751879201568860873649486635340993782390632499574889246281612144104811407170791494944349662217595628548035051156391619735996876973570242111411769326543768830751000451564347075639778988146985354124944003951717363586165269365229592730920379685598817146293079414380993667807120974057612088901531971030191814416866903219961900171708009785616206885439984572241453366207716336315940185922490855370427195073286296573028070792172157602594485155907449821903715606251487136886531044973327636915191070847781455535336844672915221270226042155877897535102911875289559318663029920306328601893332166911572979401553315553844447476331677674083511755536445062229464511993341332287154683781452939083358779076052130777256757023025072092050395083660702825938372219200423738829757738313936902375418796518506266958306197763980114952136927434233966633694518145930136188749711253923854432226451556829158878622753882422)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36158464879360094445570,295010370201167567222087683,33797732162838648168462,3723878398533872664338930376720,28383405287843735772274064053456301127881174144544932402648910035657072660,459410703171492704633397270,304671738954750240603512855,27585225986602111447124855753580570,1383071049302100764715616756838846982758433,478752777568851908727480355,33832128924828120125821589575049254,256314707251099346485911594,3763492480381156550304350478379,33060384707474399076397,226094366260204621716725808,223678285760878498477252657,10385851600772502340019491095224374,3763492480380742148762907877431,36601078573765005844539,243021246520722781740605501,28189921856644709294144,1822468997524277513190264512578,2297839182273679124903813587011,297423793973217213431914568,3723878398533818590357076353098,20284826335851861729320266833141837,85080734083975374691255843334925361230,3882326258719940343936451813457,32616690140372225564754,5709682301696517132684382637595283649372758104,422942885233811207772622804270741843657827057024416474059020083291,270824768637645866464059484,37488324131594596032608,3297028587833335905,4594082886394814562,29518339688731844583523,3464749760938204302039948295802996848224506694518847040102824460329060,275660471844029208750071909,51628598485739582324575917414072019693738329615553943162495079,3464721778320697911757295343495447416100228982678274927912732534415464,37634745028553745965161,308308554216915279507202154,308303831273890294772244587,302264220284781502705279084,3464759633764803591346028831806147998572302764955619692074255384485997,264782354121762259545858158,291385954105702490733387889,459410703171527889005486196,308312390563164690628419701,259946208121428378947199096,279289021235282238562312313,454574999820965605759787130,28383162628575065184542478165169548721057355894453040362655406496488005756,4209143639198070324804252409981,3050430545678742395942117089406,3464721779927856665310839898247184863036167207147329566657481995624577,4129922732009214690340228735106,3783298311641415384663353434243,2990941722028486155076035453061,10304553583165017636569135665094790,33831970449157917228006705197621384,1904766324853439134204654437428759879994835368061875902708059601714515771646713993,10304702164991478743359784409112714,33832327020622881016240913838645387,13955288212542417243650415401246860,23041778062452503310179474363818125,20608176124192823071773857920721038,28383108700452198909159087908755453509526193548606507815620464130860687503,10385831800987052239343518724268176,10385831800987052239343518724792465,15091123008167146522075523541246098,3464762924171193771733462700641196935053615414363608349111853515710611,5274040587752291319977939710025876,10385792168770284373316627180757142,10385792185695245956060604315508888,84415876746671973370733302711711670425,83086648750910034172654521025814077594,85080734083947566003203784101304639643,84416120135610193864954839932163858588,85080734083962073113039159651401113757,83085512698250258351621328679371317406,61151628056164430698994070552520237217,249922448552422045979533735536020299938,2080039781052617337283866620197561972007075,2227044420476902056935878351458190743511204,127827554238110219836215090377607137911944565166298338930418266924168350952175554073108645,14317775398827192630992840816747663542198673574,5575817938813371564616359048522071755047772327,128617809089700860333219428829049656055407378112684,1017711554404873293105251045721857102048736365873602734,60664682252001687756168255950697324383790985523155014730850488,305890702577699229794443449,305892915610443749014708410,299849172784728667197677755,15416443847322498311695915800862909,1842276036823921285408309911746,168827047389984028249157643444226367686,20609146767118862710722271262974157,691534197289090749127813928426111381807312,28383000808003960835730607639210357488830398591549800016891469318490857682,37045548195469024043220,696982703574217560389443564147258583032023,696981374102595161235098419262841076457693,696982703573979861394791368157268372234462,232514095230736146781575255295855566050784211045759268245967959517700301955297,15603867963470372080310597427875978794279796898865458512579803803888305639596896461026,305886274782577213576650980,85077488393296385530404268844738584806,2139417916241367092773257388264,2337514925536680037839022498027,1904778085208317735719602791048340522044843690480633483791523560394800576466952429,305886274782577214113620206,232516414177016087041580156251642699072950066159802325486965367120585280102639,1881890118967272017599482241264,2357267558304572857429726273777,281713808976379604833345779,37488323869906533654774,3109858921414614328486222700791,2080014525801965732132583763304575209906424,284121477454383237738668282,37488251812312495726843,461847149182795861154799869,232516303749110740497181430402119214500962973479652392835761916280368043827454,307104350925728376260305152,307094609207254655270035713,10304702164991035156725125017772290,3464771153100419100129263283157796953552694259305420652935544386265347,2505874764828293120124231491845,139587679539010991618061380283449617961382667723014,1862074615858022673997233529096,305894244640800547561447690,19797890041790804217986280237179149,232515089041717502449790374892265950119394546059017416068063526649145989177614,25962752021863695295038106232693007,224881455133263923552755984,299839283726515924628971794,1904774467147267803964112144489322687721862614258943314474371774305414706126299414,299834856075577276946227479,379621450422038109479051546,307088411101351443051356443,25680462072496139051293,35130401162714250326662263813972256,1822460533715320677875035840801,232514868320686801664279124362773460780837579372733265758623779093298986000675,1851340786573205404646491160354512563904805,372367009952535204732903719,422945697375388661005605002704403440692381470879655593946481860906,2525695107773648283055474549035,2525695110135119790055116448044,37340209683300512244014,1842265156787323341012868407599,15603838309837257831418944421830740641596450857547538919625237058489533149560618000690,3464721778320697911758757157392218406559684494795254069991620312211764,1904778989392235739488553009542017590990359825592577593702380608897738872812642613,232515309897620347610398298827271769037899993803148231949565419171339958133048,30911541116865416832086569659441465,23041778062448813961316353404707130,696981374102545613409348063619647491842364,2387025266911683102404143882557,10304424795087642664599623622664515,302263925118853128749949252,232516303910898401510629074309022900796789901823504920579509380389032696914245,37272306354354142867972021413906551431710042628423,383169560621908991149091840032848311675872798493057353,37634727007558166061386,25962752096817538851017276697387339,3050424501787622185336264335693,3464769506992892156512454155433187536430566524825935051114689059529039,2218597719509165467968665035088,1312287004127291930972083015137749562171730,32322569069099636367699,33059411971728812843352,37488252021223999971677,22433835080338885353823,170825919985804215274309583064884650336,170825919985804215274309583064884650337,28383000808003157293130731788576513294222588237167158115413139507049832803,3179184780067605682460779094372,3179184777706134175465432162661,169496854209695344951338908558585831784,307103760629918017554522474,37486918810581583503725,23319422911065019687279,275666374730075200696230256,24502408684908899884795727566807409,307100808394204299137098098,308312981777786339131892083,2307781386147956292213910675829,5709671387402847277358333035455413774404755832,1904761800178355455231254744276138101698680507451854329754232954825306936997486971,5709682301697571530745411503067556399972753789,696982702843971547809843369277776825295232,2525673343418969695718030811522,2297839181240607400385604395395,12489675117109112846894033588545817562780934532,3464762924171193771733462700641192947369667673697246769859469446652293,1904773562742264749328089691677165633033548102632186405926504880044178081510760840,3464762922363339494944341863088852897952849262705261000276350317011341,297422760703314519340654991,2466199027616472814692344635795,15603905009701369873044612486092170094292529732117758921195472376534180535904257352112,380172021611242407534343569970280103652041603674218961,85078462147038648756967722251363066324,575682484528871066389232274498154059325484565340725965451656235642071178145312440361420923433101829251557,38633471000421557761817739972406992970233004886579348359443518001906198967363996144888146772655548663992846328306,70273740787215706407050232360172445248519856700101284061698112027446485373300552989247160520547410431]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 37752552663383940209321747847404748247237738953430443834926109859191975195509172244068952154596821783063187380852787299373092957468336493732273095551266193923327637086071698607353181594507592743640320554627487968600893374131786484281717089751741327438401378040460042614604852267080987459540708563973045667248442085760839613509317054559261742529728576885059763162410905995824033216487727366444003096090849292135828492179845072332487276117556048684438604123086250603608102294820605061609480825121719503469355902132485390288750050623244329886674050578422012012256450746293117410026267265013872919447399281482990779525580930668504147708204020451888650850001179679186853261688023573307190429287678195935387190305374192869548378857751091251359337928648156402482735082839966996537789900886247659291985637450596183535012452962284840629158101067999326294023888223119927032207523086898737662277640688425728625494224488440933105667177923007730893629688968270494702400075119999707339089794703056634281754694539939138738942233543025534144779534834070020101107099347625471789610451826767390772638249130180985310118837687242868606390222571752773932854289757089704453577490950492416308365009196721117953394781077640706010697591798856490314382485274839130891729628518752824361516025160554867019586342896485367496209307313719407863037757849586939085897847393562514135338048548640426580747933180979999326841868161963054662420829372003729194370360456477859114593758984876217678114501654097614410151466791207998173878135469425776770228991069594439568823306514195053177242633583908018616646499829830839238519905392059356408609365403946265614949253522912152891848626642884621021327031220474770070751008703609212864966863604210423314979401897759983092290322992799738242956583111105073134744980721540547573189767457453953300122291249019482764763169222631346303386427742992409372261333205802029988246722861322586551720332937702212630124523299435469566853990432730393509959123838603331849089972127860019693589607450882856633626127835935129866968912425788266001825850018356971896068659972997376353176697022856902263264928208588129203428354929244034141687217466401217657062648551823458261805083047414254239018666855378852154392060861428339883865766299258355007910497749795534553846681380157227970810608805991494777310247883595831497050618445397358980041162354991369346354575833474421182668313720550980826112570582777742363494933239220593861625912109835048382178017819249407487346709321088522430242984983465037865145931024816020663640660314147254980881735954273027978191683144890163474310324873007991518382088903255175547284073018457059068622175660737110185934462797660443342322362773477313350139533736931233699080262992324379962203885153465789844929326839851951180443120476152834963034325577554089977197845293225072462021993905705665348541589469138728464024685696990310776963675785762618849306684588785721166905813285809484464863097284484633632083568122115813815984749704936476251950958429712041346463534251330520404367090641604751223871715234994062737897985802950850974828267994937037042463498678162972094873868829201842103929954390917794676116888219157169768577491231170175705646471630513899910067057291983285697930625870903400303842251680199157632238415518299612022459500592244394391674670269597937904187717324557199561499163529575485178331863757098833991318000144062660491062454873582993231249680018182366263900391335302386448196895823466079425701938071892787792394081785795086656382925617855806108511322914420903890321430808974237855841783154864445488795362711891167620608067435784080086374944344336497588117988756575586481442666179374755049985019017302212455046996768298677513642945176157364287136613124)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28383391796350062490414920200148775439359725398948689969854002139560321559,37549733305516216919355087254947757763032488670834185838087652401700086327,423142632894712304760726112,232516304045699780551806847027618607007957959436770751768418532213137806893672,18498547963760391418614599689314922,225993748123297664182642430146966758310,422944693063642912104364553868867239409423416374583166394564518824,2297839181240535336186712073129,19797771191084109182061381291385772,18498547963760834194522161316766637,1904773560312715186152910277854160605459513959999826848955472602026481978289595313,3793203037191682791815397778354,51628990816576145501011517322472701107343550845357901246014387,279289021235262444668560309,5575714469711282958077487133995394173210141622,3050424501049698372592063325112,305885831898583260891947961,3464769509805131831643619580382435679340235768261299651083314989540283,10304662544861459577661835069662140,33650212088485540111293,422939670205163319306310466735284108321515403077799086800995984321,33057736388566185255874,20527650692408589871099438636049349,85075865751010491087161078162454324167,232516966532480749770391530067274890711405103046530907639449059814618990289874,15603719709788089595841136777018654753901879713354961026714394224326353496885756339156,1399406596593901547714207116681291455800278,1904778990828001175923556427258355857180896834963078875548514119050014855092610035,85080734143383198392956350007671038964,85080896313489655757343784095185216504,10385851600767780207778784365356025,84415146342203068298585222166822102015]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16549935789070711311044053680974341209790086236836288392133191060335754062520371299780165464151228144994165530555535132065473321048025135782702165456058201964947253011402591799237781024876718390032232376585030325074550082323553970671423743369890631117856269196582951811601864077220407483738115205179315395062456861483665245902454122968589486545878385818412191565352439100835879956320713770090846883437644110478378981165831183889232283037159223583219998032458396237648373679779412456130515147389540046965877966626941701702702488854916006158860143575480104825476776883270319268275976202969056557093926171788561949517818861422336311148630274440147801091968784264796878337175790344542983864988534386499548014740943600552838330681554086596385386691403464986593216091887345699434537009188291555644927542515764314680480045055110292728772412006968752813255095208728182298704961008371977662787914689680226173969899063575106487529855786337055343460613586740578331284060641170234121900322954857664711789966753585353846128499471393170811697562661716552611893956628703760061270279921288620079186766018657314285256865933913002554731477665786775113798436866451752767045465578806465304837102316072327025027850952794036882037362418635090393996173059265646854575087666112100861755581410355277188732025976075114031769002655289850386107761320140645423277183411713298450352837275738293556615690906540556595071087757214309806510855854690990611368166147746136996083444761360265384990071297289798005072798066185437328944453459807664328405282959692656063307359013891449295218372291780089478957529006325417613343776582725397740804797881953834315003383375556702536500955908385710336744105268534122954144134966421787438802958067966624827723570799111841442240345503121327213263232601216661478768450189235573538908604825082490094636972055826251220980299538173483289071837648573766500417492687060744465684322919387511620198858535641169346682189354625239736759136532466866130094974823630653456505282597760348917397312028361357345214755839379438755640702267717094848966091735097984183763700403101861407250885371349661657752477033421889170892075313998195504322962546449476859235979633741486093539880255766511331213638242949672424621418425181550505208943395580358771217645909495350567685474418809549328360490962185238816874961695773562443459707208244623529457515410574923652856274857794618793904956937294434598498607428547853837042521807087077833847214089278665948407960259039108210238652244661456410090869896500614636361456383907697347834672092618190237137985046319042294812092008178911822054626848286224594066075034801940300165242229334879513189216000766689750590839805291531718369570926835955399117642966254417337061632856235292980787952704572533341042039930668161573634157057111239633770667853219808025933494370424896621274560407664892862527432306336233711371315254705930647400481833257396027320760798754783117125193699312)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2812672312627556874104831583314,2476107384224474260752939000964,1904778990938456100462364888783854753909529117589249629232279570495935476612899973,1047158847923870715053044912639757550474409154006978283102206974065101652858347581523360654522,658851137381501045643901220359262499054994,2525699947904559663630645044627,51628377710592687136760300998885774711361471901899456912926100,3464771149885390437262230727175014447702028343713402157183495039198645,3464721778320869560241358002998490808514258154562440131474095222400503,189001529928557537797526848471762642154205486175922891181932157903271074998028339081750012,51628377710591225501280384620177584290782371549170771886974462,9991730312033225483030419512457138909372327423]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 629639264329703507635747973427069585227983554957786914835400850411172015963671300496017633686217892139468505954131526868008298052430467657962974078696147229915924631133991474217700514111372485616451791220482162691931139125724213338167468823667838970628953233957453180930071526137330650775478384856408208292942951247744576829508535330200839407420309214745683261736325067111658604098625899043486185589318637869758078420295541879751864720747506234568520643748419584755924106629285985477291540770276881436418845239015337833427688692002479505164796864946436664605715261435504567578544614518311552384956569461750858258790536092226890884304887215341441939848335157274693848698703510612844699944249516972169491360146669622638334898486333147964885398750684974160935112440095319057985776714606878348110594598197840132154228138012028187130326228689433190046770183226595715846084055630743875701175241362481399420807600729834288375441353152019574248985730816098681034231978440951125848755041329712971039620435089066683176023603419918855629591042268842362758956071882502180952698535952702626395326731363711952068788238150135804617220606046486030392376266890581961467159905406096864622983849607664388857381048894706892529361154362403572285481729011117432958695297515288215325180219582343926635260265334852282276227765618151678115847097510801914130711153751958081782041312941984182541795384033289961230803077476379370224776325861146583824765981782922166714755477552136145605903105041502314367055430934413224370349219593728422002372616415323967170362538592793541891580082258797781811880722358861627021530886586242704625251536725117635864808807929054003761172937520808473456133902940521994579906375002335758776189837359645271229498096387416781163539999494646241082224161275276926700057771920559796459094599669738355611095672711751147941695900674867852214295436284158057006378773825941984166049365613919532922218177592969387189063434366967184491668872911076043955397602802760933862982051495636335543162805453516072184045670837681873207956089199957924283483518431418615351601061860377676247429186053280911618281636580759008056504269153250049259277924243073313931485360604245734272243163795387776339779245439101623635827774014819666111688051137564036786190516321240440814017533455166778278234591867341958808811665760330367418986392577289301376679217516739913202593675171882453605895998457423689810998288792007782127548128660753921063929458972973372127310160829631335409000518320844258140757052125668363814995076059960868027278298981209424327766848873806305749690498603798144964531229152996791769494110684822777994603825649252318160590199971851286557508879453819737612327308760989753818750657802006275471483199699231372535550394084808223622562303562623977339186290235994729580086352668586030601751383422586052409883711738974254878966916)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1904773560312715186152910277854160605370310980534932164006150704642279178704430624,28383337879747938170946462857171073205329531005377090893634800376272037419,2466257056055832344490480379491,2466253429278373500602956260964,3119763651097492908270991451749,2297893588215584686489217574503,30830500685095895032000235791361641,85080896392756504340539633194451150454,3763488853161210035821708486263,9817646992406181923368472708720251,769322778442371271569409935254210558412294831508661884,3464769509805033692061512325900782124385478647482662231391764168484479,3367314186239072009213235209857,10304583293725960377582953639683716,308312981777777543038871173,302259202175839142352955014,494463352555136346871113355,89890692171015211837090724381054326789811535914645,1904777178815557791925013314246360871716786847340702743762655766022437206404015768,275668145617477685215930009,104453505264342919999652928331885551329381903774296082666140267960117829022675836188347805735126771363,301050571432061099081246372,20690533961144451288005237861164709,85080409377227021309897257387905951403,696965421338087841423958048743962008528557,1361292982525194772192424138411821926327989,29856974723799454220641849069545143,28396621405951763960486484759193272,85080409446566170472139975737039693498,3723878398533872686337485448892,3644650234838854613822638237375,8631829093841191302476689260191927645102911893593710274245,3644650234838854561046080104135,232513542619161864545204316239824218669326330572471814843709282223803875862216,1904769038509566904334789626975862832626499446084724422644932688032331680325740235,257527470516030837902386893,84415146342203068298819446739699738318,85080895838117053451504992681966085842,3644777174263631538324915103443,3109815400085126236027799545556,3109815400085126236027799643861,24832019504936688283695426473048908522483523177334827905436034048121201686618468198108,8578235628734474761868375469651469925118828288596926171631064011858039757049895611778229988435705,1047147903898251313704635677447689199843606968822866964309767517789958567932678104432798869263,3050387024349236269293706848017,6239019592998017307529205662083472408615183409112606255685633161352801478736496965126667920928071709314197267,2592650813991258571060334393611783943898562567963945919631180954016506147065450169665135598019519044764799618778213033756,285341177433676756256204573,232513542619161864545204316239824441676778315878703230200892008707418935666462,7009621682119155573772337597491324619296805700284656153368451360277427601904881310412799600187437770166445864,2773169452988929417928004314924,232516303910895109496932951955375773173671967403777741659074619600161253271342,3525789855851890215112350803761,34683914569881133918002,3783299521305122741461758977844,17039772999334722879350224727990971728993462069,15701080468230212646199895975885553685433952054,19067307292589652831886195015427898,20852822964247396924877779188754235,10304583293725074879822016734471996,295010370147117773816506174,25070019022817670352574199492421439,37339579100177643251520,4209143639198070324807473801025,12549970983939244985384457159423566361285602750305863586448395517360487846924136996191535930419010,887039541916594045176463220634633135224769296452018322296902846770241946905577133232069694256278852773706,270822702007711306288637771,1047147903898251313704635677447689199966263494833416483745113628959596827658569940117756258149,15603719709787537361750538311094678790610321887403805967667779525690133029069818898286,1904777180140908802998055676399934966375568970059407774939598999712850349770319728,1350382009572163308969005764860145101973363,1904750943344854150026019879157092854502530119964677899463642495184461956259129206,28383405307589187858370926577307389889333977684160492293539971034680043384,28383391819388331496444999033025000466731888340667348140168143391083636601,28383391796349258947746192276406435396485677078673196520867397748552279932,23204007592449162097017086804535165,3109849250008075445639591143294,2080014525801965701904715870424972638726017,1881880445199243575965126469508,85080409377227021162323304798229538693,696978715322154330954464206320450073667462,210374345297958748374378375,156867889868458060900203347353665054600,1257864358263297914518566250377,146896732600570261931059134124626913162,3060342533934701631482004252555,1904750941136173994354313758636638538774251397713493217502625468148204942817109900,5298052459765305882971374775033397019279417753140122541423330941085581,5244132566431004603382040744859357757932143464295041396461123720587150,5459812139768209721739376865555514803321240619675365976309952602580879,5500252059768935681431377388186044252658377982669355878621808075646864,5338492379766031842663375297663926468616555116134112443735186414151569,5459812139768209721739376865555514806647922266035545019900152660273042,5244132566431004603382040744859357761258825110655220440051323778279315,5513732033102511001328710895729554064668514908520447121272159823079316,5351972353099607162560708805207436280626692041985203686385538161584021,102809362300430294920269473049997855631651657730505634500542138786107695426558640220005474877357303702,2379065194834043080646387520334729684635077553206286002387729659587035370898007959,15603719709787537361750538311045638933303148814294190972407070522927897260831235319705,232513542619161864545204316244209169857576484626385449845587662604569348876186,5500252059768935681431377388186052228594448342460216434417206909904795,5298052459765305882971374775033404998542140052356996750526219778172828,1904750941136173994354313758636640000454294692863112397889575676420025611358185373,5513732033102511001328710895729554067589300744571867319023894213633950,3031252380973716831505789364385853091123476974284764941774376184974819165353486240,15603719709787537361750538310947535269424884251025099339591441089151450096253848987554,175073382935954685576056301885992030370203375171769873624754916756226622188397763296962467,1904750941136173994354313758636640000989577918489491065510208860953406968772634532,3031295803007180825079073203505231348955090258745240180064551526993231646917076901,1385312289579313118168610528528218824614238883256637290921582748115433896963150797598739277734,15603719709787537361750538311119210691884741624795975119460077952932913196687222319015,6239019592998017307529205662083472408615183409112606133085989892081692810068734793101933231428941934626023336,1047147903898251313704635677423001609238409285098889138326590247342924274526857993553723926441,25475914766626949163748141673916330,20528215261982803525615111791060907,56377825827973983315884,232514647329951307853707958111052786746511825996199464085239947397486007035821,3525799527258447132141183707054,25962752060549764244564007510255536,1904777180140908802998055676399934966375568968065241213190965192215145607364257714,233954512971087010327701327562836813747,2337458097758224101335254607797,23139551558472692111782241308769751037253031471667018684234693451303127547756729123481269804950798345254679107717037996943299,1742415210702240945872845164447620582614984,70273874319003000985653607258479385069055560663236743413141666466544419105322727276425979115780974539,1904774464938506712500227377895554477688061384560156248069392928087639438692100047,103082768759198142749966636860511805316775415913097703547135839330237777491909890068300344166796142561,25963237370521864521685273725118435,6899419520476556338767210470447057017871585785142163357067155920423682735626268774487289014658644833920133109,842214295965124975986847523225582433334490380128302169805082100335918820462999219694435051791068631803894,1531978880118466878248875482151402068715494002090724989476136558310968714357281370697308973052,684586947933458846424518098270539224022458426704754051040252930047]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 33432500759589445035799090879552929856327559131110697376952278680127286130705398652618362987115802080124560974392279524236760465654490735784038703001596111815888700770665335192176089932313463350294011558644343125928614714750694369488314256516510367401765393249611160804791886745211176012585977259935225655295382304984073777754887500241711569737521011246895898799464432518384330234727988350555964880658853888305410384956877105706337675230575750635231126419857780937002100448733969319015654851849543031430310974682848391689455920282288367557156018175503720752283561372701529116589056572634180997717137098969316649679988624742054089106926864655113038324082419542534922584579047789518421933352860009064881709149123836117508361147081249400046389136603600292462806369544373928108000982851203757310741250359895848264793193981064134452943247769695476792199554745696722933273502304875362733739075687633589752068424442852537713229067684288406620374209205056603466458296637360151662301142279890058727026710860486471485225500145885388886414929643447806416020450523663178683286557829942469010656512491286933076014556660336174944960264869816187660539543764022510669229866017293707773500472438611870208988632724212401210247953230854750666531760102152434619847069058272800185030832669068235966040438706093056372840222358959495270410432880798034611435831800874168507123978675110579412859694443576407824811908328156294000264478565704320789386188274218841822780577296119934900401414861747375759881933642119599815413307963417036486602377488112705145550337263904769060359667517338300426917845336413430813458285767913856228061405569819632335799267416907854599052562467730422131873849169297296717126394153614674240128863839581634291008711998654149046076751282807472515390169523477171559261123942249809702044273390232788872323956271110016530707205931472687809774796603901612453460081290633371932118118721900301321812343112887528159271118145550564097816192113895373662513040204948849002847122764364589804636542785553887370597901555560873855637768374290514818944127366442216168757647849941729447951327986280346036313746901707754912906461160885546256233580159825311933276955754912564552210800011424490239561185704725988882813994570498348439845890958007218716649243063796292991619598791131859886295865519783380347870924992703254731622457242774403804641651189168745206301149967934204692721006325092807631717427131778291011610077048714245513500172893476068811228858235817952113592269893407600722551658053253759017712322343714548361333460751924375593251711090736878991180820586880049403627950115585677839114318346319266791958806921077173179363246202708927450928683993747501269303955689972927478395479981234295844137675698359853472783578944357614958921439123332564826944491976648463359807429153573890990732831724087666256508320621722428721834817250210166232284217789924565726757081051335394283197016987751245772851246975263252591509830936510477343186628323530309242152836236089211681973710341347503877539945920073781770844550493749361640162736907910214842195950486611900727565314955860075291180223925162694257389010884447452192547182869494520041592671605000709481552045207587911343836758605965958565821654332064058634101074580201860785373573440617580715931026172529167132069436313234460202192789606116765333357842071292967537082973)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [85080409585215455757492232271201872008,1388518228468414222958128413145519151163533,26043881727983313431868128942270610,308303093241988962637883596,117296033371223016865958704832009554993493043914963,5787265938733269178675728563216469063397581569285652654294,842228240789994157863161400697854546647764856677796138452648817304742637575134953127778660473296268699865,8578235628734474761868375469651460052694478524651450523174010110820925261692115039663608121469152,3109849250008075445636906461409,28383000808003157293145697565342770835115838608728270119817204225666722089,1904761800178355455231455685103429058414174501622059345680705820462013426317568318,14051836868571134887068456796574032691865629367587885065317409147860486091613649882926431147796917,127827554275176354477213633014322797681013995988624183287146047889753927498322663934175670,856121360326516430847727305350839374640110837793597881,5709649621961220975755141135729154701633825211,2337514919485463383940321651132,33102090922442304257551995165157821,670545729718405168598410414538883871134278824163977663,5068838609234594037055453883422221833982115336138616910503271175301569,1047163324622244695877334081653333162145469524144707209857075949660165279483583539251011037655,61151384419650298246720495578549463513,56520044646779320756504616224882452839433381429312201777962247390733610772046902305981891290535573012412077582815,11676261241823939722160096949706681390184252980382460056887545229144211599819728348812399659685026327956142729475714585713230685955598839,38633471002666224485667083899478286569510575847365718472022859754910303325901178019771034414203175303288030407167]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 137696381634876025742639546010164811114329438048051617811550622463280706600035448409880521954531763372132795419899011143154097944917175198104268401653279264490693749158057277947154894166762289098616344410380120046723135482290981880879941255451093182987109171276519072406564074317233931517435805218710309383406240592671447367945146762071795293168348089841892741094204309021885040842929137339842280255699694563659751799389537613183843391619124243744445792049764736719374454149973091234860577533565763413039846546216486881991859120400207886432098044531810915571027823980810555532393338820648663164813584293497554256910136604220165093478996709112035866290338290234272824202511415646090626037343827584344828712154072213752981876847951737522302192566563211349958715325499024908993299534286896534531724805435366939195883072358179597022053409742288926244525937938487922847236388792808235610014834160070979222250523258117766708080812944011999774773293792981172230730934971420359554069091823930787087691773347987610257626445139497565707876071979667706374942160401205525375709615869919893477127593630149107458277720900605715587507739821686436479202709097523064847749214091502320678944954500617534564251341838171910059465998835685249884337944048222898253241433519676727194545127871437414080456777879934384430671639237860569247803694863008766102088011271753860988430542808331956059769258650404749473249093408412640716273772227315777254616881995493640638694092523138572421833266350293618282289100408014716534234068099785621564015169347525679668617184351780926540512637862856715508061793859778933321246169449493681845915303638506585425567323827189924389295428890716561704139400874676384398629519151227437994086385754139111677987411646581936487372390724358873481576671187747623118946693396044697392107810378308734229306440351138143362245294089559134610691134047368796626122800955358427962734748877221599372011881679527230651572074491107486071804147875378685024144145282384440635312366895204686738705453817598655448336961738135015425193884330205913704345144096374337528583645420405327746862133341784899735264912738881389319061615913033133395064048169431413196097557228502142108819799452233585099262349368187672116672599577858850220312504133563484428260055593428723739597630090140135709019869169475834062025914325300112769086548600063227174740522434369350870803833207049270608857148369649249327380744020634904179843290418418641532238547250432519852016393016061350972452134755937786059298865465237712496269530663736266245909531142634991382579066827951483248128596515555466648343225485816428650170231668355197019669046166988249978113162745503119775973943843947366237606350318765978758122005089411368902891283223339208043610321157968733089209815950804239525085079784068456482380227780806319762627433356227772559754489925307758050042607608288328)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20690375444365457626779567489067573,696978713618313113437352023805950757349991,2525685431496448285460955179677,1303830852408131314402820702728446163821978578926933955895584581761349508125272655514129312460,51227280885290004934972663996769741137355596860074157300165385,28383418787565333575169492055029975535515345527309623883866714079488813925,788460422152857674933468908491939770726965816942730856348997269302912442160599099049500352274911866334061,232516966707728633040849004854540540111000147569176258114083673873515407125433,232516966707728633040849004854540540111000147569176267792573942644439857933242,169496854061085720575943409801896963003,3138913080782832178426913936626762196948918963252270083022,21238995465752261392540288969767138509410546503249676571092107533010364334496913090226702143920775663234002889699119721556968,2572468365525151274963390496398982485989021798450614561922660801623711162428822698790875710862637636304513317430916721663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 11288274214735203250692503299084920731332377039425023359005845958647032911866846522405759239960150419305564615026058236240022312135278487758345188102376076956892382831576939215750171273336957162895946002356985276069072355989186144282659505646629831379687179199749603945686181804490235809334145403861435085238050499956507635216956462426707236375084830957488241844845423647569694281272964039047285564427392907033577057154850656346784896302690065757587545414166399181332525768811640917453293370744743784568285611083890912533139761786933514565251588757917303702879888916475687844198989785868013921765247197890102520675572191817830494345317997938218839999307913244415110984186905614925552572089025696408265331010666345537937548377888438350460200641973285836896113248280391416633491386016460888087348569326175283134581978754067102598984258782736244501156367524773975996233052341034523719937766921613269556644973911896218375398790869046782296616064339300109779682752350496456047554015551553672119810741062226012184417142505982483333655708471304585138015846032412452949342056153011873603561669889300051038385824419292336192653559085981197879537388519219405210612511660562070727750901650818360070525056009120543171656386179416672394959441332349763230114462310292719872453473155378820439059112675595360394029779163689880733172453841233434848687258211609654227619807209214274741417955807048138844621664087188612900946990573112987391841057160252971713062945066946217437441760314710838475689788776030968008169707346338303501052824079099489905312900515235076532585716983367381194646801758842470207035214227685755850391360020380657177596800284515750713840720663200430266881658388307117664774812926779675450692269042481142344768009311058398918508266586772926331787885075130990914693487884414081295996580594144131953846356126487745491239079889825275564510012130328996506440571528345752526104280015873115155685325459476841969403753603492588700404714630654731629036396718126773791991393719341781573543806767680758703988051340981278345244880854235098359233948891879997377590626541906196099719890859824871264623325236679868223386928388150179221472986678624147707800010998231819178182263735773390166079469518466949424960961448630577294709428520829871556818743385809559600714666360957424366540490071264476721269065794702171456285336539393855963627498005864589173027034949713716536044364580690734707804950029997864786712177550776280922880884372994717192084909269754233507752872928651005828192210856791277582171759051924366066082834030899765536469351767595407947989770989541919700038647260612039740582699428512371597923304367538714106687703416775437978560696059835446861158617205459094579789152416059566474717599212269223866483714359318166367322431116773050632386609013133974772135901568044529)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [19959772942531243344146863953226782,15603912425822835635214354077047581788061759660724995388482192102781877990863252925474,9220175660043179030473204348756089537725951694070435949705,10714357124944712883326235380684107512798903551405615290784572704139426882096759087380013758229648,19959772940112653673016272932678803,1742361373154773939535222019225104759139564,2525695102903041231291102735612,10385792160306032856728919042075902,308312980876996044913454337,3464772801216177144545297609662206888871062788563430946194985386421548,20690494282981713766736715936541997,696975390548056225875153188067653077052718,152372072667166681475007561504027795311918779608370,631628548027825968567274027711865625161012,631625222361400860412625312357990850506037,696962761908540608199080367501324048969015,1383023194335300045155510359189676168490299,85080896392745624008163101531878468927,3464769506792024823156579684757192783459907501097827296335696034180418,1904750941136173994354313758660587801443467315798962252388320197915658639183654211,25962752079892577376419072032877892,25962752096824622490822376517250375,19392311138087768353205249578052941,20528136030194249816311767181339982,373576821323964963605523792,15603808667061087889261021486039263445583166841575035620676058912917562259215085382996,85080409585215458709097398054878621013,2020527313223504645978260417878,5513732033102511001328710895729554064668514916984403598107061101210968,19489302076080480916655206566582102581913700550090995748600242368768923614268711185769,15603942074931385551957059355349812244372449917286374047133152606623712559055439310194,5709682301696517112872505862614483629014396276,297423351251339651318590837,32765309057824266595703,85080895838113426231216180445368462712,17525824359297684404573137770524025,8578317129074300413991868923739106235248525435537806643922271009585024572905818252254588204658042,25476925075620418874800293379222911,75531875453879119470038873382441761435183736692721143139446149,127826400600564431988812808040300070829314586336570327807392556358465375876647424690662790,3723877189608089100496201887111,1154338820309295081976303237656927493959048,1047160836973871544267695691824350233226384182215287963181592080809426684395520794770277313935,1904774464938115789982142819933152602607781049618679887502965256711706686295813522,2466271568626570575576516308371,15603808676110878959463334556694534383041857081021937940399268766454564334344290086292,229719372759788563813346709,2139417916241367077379289296293,33059159596418252844455,232516304045686613099820205812957924989307347914814935777211364047440392924585,1904778086202034357266154338420391123374868408899079892105637109709446212802751917,2466234086612419232978899840430,127827432828720577193627203780183000964000709319503930047435956386956901773367390734560692,1047162827056026420880524969236792616221470522145690896990034671943659650318828534990027795915,605616388596958482740319466796473584742939627550207341125727956431,3238215746589348204029645359657004972637185730894455602141480883387268680047141892168951712424832530289467020001307176443,30412125474414839912562421654167940017602583600479340385523696909960718323170278726041426651846279795881427511040238682254847]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2543890983393097105601798116178946501179970843080443681941799967607265615223566923259412254292838275743199682468009154286185721193536193667501333673659864951638081531200147997712175809664685485030331491802443891258011591478849462432731378207240718705750078998004237889438944545516892463922832585319216408293542484148697080483834141780980126603688449769679127230567528373853270311703353352770057487192255171601475702483840783969260853106827442374769691080514599436616929913518090877914273361497461521650215500412494611443974536068751179566977358852336200211848015054429562576608121324397995668762244071390894280216940681594720409548457047372666935743811799097425006543346290497577462047365145196481814636431584687224394731205460075376450407012445912253163480968546930152016610948528419065788235503079047546419001813928711884142438206852844056370981068210749848316020383612388511490234822581188330494828866414607755752042701390265205802550630952970877835389591834713315035366907239892377274734197951313427368606087843050365973814006308392704242077842858788847563961431574087174041850932774389270023365798978922151596304412134462573969120649085335176295688972231083179597225724347682616365119681530283630355414048905545345793341438357586022674361849479756496983946228153500903146397153082133650779896080621606696043581982853907028775382723472938224997423427267846049965392859872704601483738054174059621603332685050863470816729828273550996821643400457399868128465249157233008334342406089733448006173235651732379721299927701238645509036229211869235983479234672497652050099429515135763902258857233945278474182795606461923528284344894688903291131393936423098603887281878385294899190972563749756841583745877954690510649939514801682481567688929782448256859472998746505592293768801722234531504367708963241634808957826493959661355299130459636108619665176109947785061957805953919005575466630298120716820669019317407279245044807392794765367331963895737308271437948179252631296740033548272453476361307932236958088781646488335120351513664968371127165957893232076496687451323193508840587469353213277783125050935348788137034738504416616907069371458434854418889964939113768094226159839311478454855744610186394409066006132322175471896652864203488476339962795084773874987768664326921598098363534245848465899327119299669472926847088634424251549983776450004046257839597329592182843617985637469793273781498196721544096992455265024546471318918322123964370283810581813926866749570686291223004014227084925913017058894720516840694840109408970475673402169590139834485968610944044112715223317906269665149573877915228702296985624956186365440456885536890327112689827433901536628567277813355673016815556646749868336541844192453746051874506397287568982743338520068570904151682579672609222703128198922375996511684092990462285148108002895390944930316947394413732131011926085790975505302602276789793218870907243854669919464211658110983054758071171363276856514591168998392009564922712390708513937709611186491728021623440476)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [7700179565895803602597160531975787409164541011238652620393,422944693063642912104364553868867239409428253996323008577056714346,628656668678496893388753838286666133186417732156157940275965079162,15603934666951551347373781890214878632961496436335148309837338622070200339572947070590,1257883702847407272653900197503,3464762926380733582592132091241093420928141516068234384494647732776581,10304583293725960485695732975644295,1047147903898251313704635677447689199843606968822866964310432618605295594766352351493741883071,696973396706349789276969820066295390449361,85080896283817785163665322033730826075,1399409925262638335228344594871771388063581,2282726179349941650958311191723165238634466535477836946596769204225172424268623712,2466273990020326920764349263762,28383391806224696772299604803323112440755516162040001633970803007135068133,1822460534305670535827316453350,168167626213853600118973111942375190505,156864157697102553364478577276316987371,36602447789014111662060,28383391819389536994226308914980076861804975957956098225329576304631001069,8578337504408024705286529796920800545011865006257737523506545203843151482922810944423561276469239,8578337504408024720136865683318368802078226344213349348110874658387029836746753931083612993400831]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 28526406168413264017712124304175245774718019902029359408518595443258418765813943913338939707412535261327213172369708235931736403799119709548172722207502189673831982640804069931826683400259836263360808386013715837871943027811984195817340986048331103875444050903210726103729091528784390288860485900418700311398907520346081508390145530096310478005510618058304248804708637815704854617089046148037874862799510498639736742252338086707253235750156855504438576877538767521653480298495971230251106865656537049562865167033225879980354565338189211301158525270060666237487231237950901266394113987208955650498993863685302536781833071452214800211248711613811866548870113751518132085974298844534942162197416945297892252299353639502877729887709060852491351983484898969118289746171305864498128678405109659553150076927085232360778443908431887967054300671826582205918260583746961689934400074016387347609681744350168387262333276128130816892584041815964936989971931360253272422019127782783827224433493205944961319718946517893819587234371136918565020469897506171365946971096436271280310719573119745341645498118315858515388571318804482538109385190222405359364844815943499497210786113210265572652558684364269648036178957453966246724877479374599800125185097979053241020444154288067740219042936915459075621264325140518682720412065940552314164556892873188173610346082682041004349045758593505004588530494008260735768087751068390966410370061896822202727280283820297832245800029611935138109506251335292409042500966943366498394926928959603199028664778975130296579958729142329468193414287741203435877970282261556519660144586503327414792658937536136293250517085235357598526411290768492642876378544358344318064432195809084402966650068536585939702391210708244113392998400114718896613382197050439774161639004364992141283115033219737902642548918804725334107245099762923613679898598240505020974977064726822793000995929938269232198391134368039550481210270435327393068443825185667533567373190264662755070505319483279839730121591494392416326582773064060581720428131708845397154772661050797622283418655797158154347423656236656188578995161945104927081782189579214985586578753327786667169466008467134103819063255156786191758829881706405716445631927265948775321532800834010232989209225698647795525721741908360061050034135714892984793656879231899448478582796515898869956955635439819786758980606582987494498559501024517239536468869155617624406113650513274926218435911570522505135494233767477188102729357236633942188270461683860854878804511772868075716423077508765498507600392792024204660763903810282643536672062069231012335483175369209449831867684381026692936833750653709928258461071575393300437073128460335986142898093840678029793305917651477003315967164877746663430554791693746332977136282295152088359618293128383329769086252233410186467205211984470612821325075857660927495063995869)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [232516745676592715959364932525579413048028935648102818536732170914946972823820,70273907763067121265237953883651939840138188291983941604645994138780923207576424663699159021182169375,232516745676592715958678362549919197185252841377675009637928562114755698798916,664292329748109851069134687919590429307205,8296704865649746943088922754848801165713256784,232516745676592715958678362549919197185253506316320237786152008788906609652162,15603905006079333282409137941868370967755385266169855353139553027217770718620025795011,499305255254859253689561540,1047160339650635134480832653592475500284566258436774645392453400016056633259435121269323772373,15603934663333048558661575852031651848005280898795839860477014744815690200977133974015]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 397183427391991823743695098771715549754705373107406782135695198538750359022806070583821048473306110337730928025008317448035889147672345057786429560613049865166520989643368790548333834312518552510929832647493062090015836774063544515651491460709526912711062770852459203635243374092640421233616234628421167544580463137135514782876951312850660530554930816208985386048610054544559984528103085938602575003075082768742439102445086959084506675410411398620901467102551908791422305303344186615265898032205660971561127036095552605192279544208749285075442515250236164433121784480479345085415601740346359691277264263992047434976298484752010046713231017791365808071345826994477069943766609026738795845227732417119233338473958446257770045799287144016904388966942216680986749041266611354831257286485993725618140338832139784643275388665459974996130150354201519106634543807846254583860011821311494996108259938617130116925101136158366006094631564430364970572429880771142286513122604802657803675846224645738794382613166039729867154044041939139034680658111357132448551803488758594697635328126679460822233710436433139666359315520643252833216989792820854347393031382857664728950796013963230674284727596257771826820730180050022768339723474970263983309864665324532501121059088701691685509148556007353003508017757653620453940657421700632278101636533093672882859131141849202609716125559820920543261472769323969806744283942964840477278508811215422089396192257864258316740990175671547116988847553967226238740074116821337380318642285921152103755463283820618165208449526072195036366761412997551668226156114116254684638901328253513229800534052937187443026845094042202849688772591756279194790050754805402135818864686949249360678034363245584221220650595963145399951644662297764283227974372850711667354214897878691889586151134171038697333400232753103112941616033932175535222071726326799526319078216528516720468474632432584556849168474247228432710340079220228482451843896147009198062627953750395696133297826353990766457593720926548252795777324368406455097627459375990113898763474749378194903055549073496158810356413536675238560939959779189360767940256953368317271150158541243158493588646145058114921570044518735329049423335658431612927574007528355062590061710350095986562266264817961025191813338658411255325407270940794759106196922993510783601131210693235850378572701589166945993783711117812742384370703665688412695760520816883645082406213760170795001637505095239462611460494159640937499766267744772906582408089020806366362639410377883334207804220843201672369852500752525216141076834539832928041749422534208448740212026147096684125733471672907840766046990694157752057901427453249794659037648368194979502426922186818134498599202155204509503548625314943560761428757054589)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [643803781651498107510304059933,25962752060549764298600600868532791,117291216078104662915382775863175424173197870379580,31732093114755835900578,5780192194506169489312706975926437113378967238734078795740185116281079293408137778630062024198468715894715053,1350362735766392808088734598193021347181313,19124984926358734189222662704111959848380993660942664794835994785580214831980814775057,411052931922660649335403502,422945496434573342670480918549462009699695738698649532898166617073,10714357124944712883326235380684107512798829955699230835201257967099699391106701138746232631669753,3138913080782832156648842616124249195743246615156776711167]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1528929888816204532514031221421357306238907470251428262718640021587348431037663967321254971972288626930262206475292666324261165239636408742185804550448608914975657278741043945372489987338529792663378469868126865240356417879983488834881344345955802865775920413689975033662028366486251752640508812875201188784052793639340523349754453882760619548123193239457223023556617887961248278872408675415658787984999833421204812346796443872970988331217736736858545899948563877009250880008349989908298348426743584481447557531638517632525349175386598964236855985645572742558764625732883329317776966914328254545280226002474849957520035740196304337223256734527148173792890474267301650275735662489023610043808650903404326608160927450636593369814698908681474168318701410111919202187831589762594327336962130390989391742202080511101213117885015612041636322577038992312998061247675188629523018569448940211375118090905663171695561809789365007858860706483215218120096543522061077454604791621583839426024763577023356519274661607923988302251846574691790357067453123873581125210347745005751211072942798844039354784207517046598800238121138450307735188398693955467936728706331211222904792834382249731351508839011061230186850632380408252503183722905628635199629486045371420953332490871816382219771169187311199035532816814097757295534201926397986411371436863167679133587557749343933012410380066066326657616350944523407625615640525108588848780949199357344355728730942901841186959272367364177277821897639410579636748157710740787734365854533239817465597711685240673894799841420800927373721149509658305973765280301226821838651683333754603165583371022463750991889513536134595114292470655694339627861302811376678114175730523991365310357262487161198202864996778683091947531888754516358061340890659677209369386391762284478674716188810053084764166554427541073403982607070428147072256233602252430135567434088845324607188907447506866334373551937650166792256623411479988498144515992588486226817573966729203179560129057620471454809003022435439148228371038980143516349591448339019524375324733083601553189331130019807793060343047920139506413011414262163605102138443895330212299612931808456005185975302016971131589408677749044483404202092407371087876342720764624000221502178750708689054642369600857356204610985684081794670047252861029626436041934027900024007092645629472619179717669430313461962261480738696065816808941875306360801248446479446470994934858069043702708273084290485416169251590713754641022608926963747407235981875529053775281305356400048639719801994343442607892332884051787679909999757731022061341365462980860238142568815264954935041185084169971938340931707786717674998131752485266883987239746233110445173864438012111268793871226233578765869394954651344796937481413206399897086300262695945259243442801788177)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28383418739838670274258199954031187213200660001435400274481529997505770521,719028335278975308929821819479648247140125796119805643287456178500986941241336792447987145079291734832171,575683578421231837882631494511900529409548124247205328331092320203830411996381820144276600323904438711355,183030554718511271850542417856341188331729826027611787244384308860277545955904719635493948,187009140609812183943214668342293565167408865066203563138044760641312331036815403598656578,70273874318998025810338999948249061413809495615702011970747798370087725272570412297087653509508019305,3723878398533530315999117358186,249919852403992777532035183638330782827,232516745622653070141716348145701866429258007955217020427690985929651105215763,1822468994720084232015351919893,232513542619161864545204316239823951060383948042695218251064597195315973600535,232516966316758386886723174023058110268431664441315107456131860017050970666275,1904778988066601611125887444120926177911926910205074419582695503799648767437616469,232516966316756741382165852817016133732431290603691523274545432483949045527900,232516966316758386886723174023058110268431664441315089322244565797613350073693,275662537807307869108647266,127825671862582220386452434766037131905987530169077269827246110228096232611199242319345063,316485544815597534639969142749603537264591732222616260235678183196417591400827815193141800165664823211756852324611542,4716004358564523904101309277306574637332658237727259362289717463169261702373963422083498225899602405768476147,21238803792228689761790056282905069797549376130296494671222634344254261450427377107737812721748986059437582289970458539243007]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10495904044481438583856640897826772410663102339458854530983452801318865872150462719851054235568350382431580929583533885657555979048600580003468218095033903195114863547080277886381848473011358977468046878725939007883703122128059753797027134114512225413558577973069141747924865598383637905375145448172917736337886006057615097786472508803269476212293111882952546431343639285475283712553789857631644141169905483409281915329384968633741621421400099978007961442993178030812301356829535333570997481177477515178881816626826524353082054959271777486954479579104237433356320021308437082438508610720547063355948046867802485953157999454556597299361970384280608628654894468695573311172876384462703038929250273566516177927375522835718038059883529562157347297469350576963509937311694951464215846447026280068029177151047162290826126135765797175805132925885711689883145506898270033037767088885603338581750326562302140856372312713379606060796771739313982109292819544464544970003944792849624694212825947180578891209797071619873212396200363067064634458272410420582508000165295211532143404068708952789463934456635351268058126405465899085419381300771527092330950090743123731487190337319152183359410777836812832662897339247281610007507886932090593513868408135473925643378328906039925633778573140381234676504399889504203263647744033421883695799126909796495196883334183716874110613407171501813434077543764593505936176020021762523936543916676501895252379667817426814993185054251713060291853797335074747768872964810999103299816601491987582020806198336287158642699537207230018456718054347883200135604870163300713520144877536155425518096447434922913412474619545757794943584716293041970425875032621688291219600712615689172801792847250265927017140827388198376379126367880823848493089386106430579860323178036759200230384682923652157651758623742669357420608979700406253098400179792484423459869127176691447683264663101215400108885155821161273376159152131233952906699477305290345790081966449728477358837459560778487641467147000461649317266090883849119566396524010190227974284494093120999377609690714784468957315850625838779902133027348630316096084255161642724230707438787873903981456833469357043301129988113515609816492784497909105909819284595084718383096227032412611175249802365397024728181270794110059320560742221122503352299802207111541323890494168415680160538954477486555992513585233382551216436389938650405932012294761792034333871515653626844238594453488401774799022354502336752865834724629172081282710565933002224897063895392091496075830691273712697585108082984208305150328142672831832878929461104447595688537859395232731434563502050236098769010442792921296082454136884983555273036632631434746912703982405601350875412565447577504603809110304943568773935097734703685381344079176290413319673005400822652856)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4040782583748739252703300105818,19489302076080480916655206566582084620058042513618666086723407610253317186377960601186,10385792160306032874743317551560292,3367314185206000234111855015594,162183341597361022419753097905809045166,232516966667278839410300046754867811201190131637531646997695948513851453912764,1279386418809919841682651352730931159234128708687537384737984464143053313734233147787006064320,144704362517361191149168922461801473905892040554178,213351479115639299944514897552012359368,232516745784432502627280906760617792734084158171752110237955182370190223390682,15603779024288562177002471501928974315279793834712097116420675640445794753534908872668,4715999877708341658672968366544483141337082647356709008485167324058224511977025309512250335352396702288885728,575683578821819050130977539313589091905888184462393278200989804268290076957064657906143705946409554327525,232516745784439087056701922629689778762657258609914301070886949929537682454503,2188882320944360322010850834408,16815458862395420647613830927671497452791642096,127827432732377940445337577719729752762591005681731240024499367839244139513151665956894712,575675648168724880394115392099937982309431654831957797247459953151802742793041381588194722863724129040383]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3054097565836374734249305382737875128616696827322703635783739510400803114397011768273787825190691719208291334736270869674583098230900734789024345699645220985986968194833092376445120686740060035540219521589052655929360987437210817451716596269371017963727898151517490102434814310193550055695925211714479564110715716173509815909809718092932597802411413303502453118570232330185930726120752817061844554899949492213485314137688452166131965872521601756848276815887985987688915750104084277281496345368391343804563738417154183658668448421774651988864742502874232496213936266064248808750574495428409148393740747691761791404235403825913485033620640435691292360633599015130337599921296001623287876903245952150646338687520471421302861619758723522316127110683266022900097625282890840634505401096071680989597729383858935281260399410433930960436448991714031536313779536633737780163300090691618765241268249916755874519238629708136104499816890556694037067365345429184269470134670373663543738254269995173477651268578895351602863831551561264052799334205407635495776643624626206814715054891894199920195306169994633126897746718615489866825721336890696774812054384343824773162523465055274700555963664778889532638380790343553570143355492370398384622340089127910094784443204167605578581549133241281993357428789680761372660388852478278127551480540667221152079830284086227575970466498707802689539968840683211167163996955380152194411094788209479031563664367365095689510575643766296059940306549253749454092581255992346231004400255374739092783529626310174894393566579948075936769903497831308163541868286547767890381960029963093051666407486094709793655438665690998052331987881943415676794893166850171624839587812148906451783354317061277455311667112881137660399118121379818367577958161819753325358865021443456681404319056293277439229088274909810275572351621581344069659827372347359228754835469558285018593240702772180635079360735320558536478205693933827169061679683958219882336258782198051609810504758796073871906540896697161208313332991164630433808192834756362846203140477209987385481136986564237562692325934695320527275969991493266707863724758582440184332105962850397217160760049931978224530961186605655651108490148086845944690668833047589963963663805416160936658045935457977325425402586163301472497014073480986395546704200509381484885225779858282104930237765144791517740368877582885060099179738209029887614377495714975837015226405093811559978665470784471528122278977074975878495003230725291910462192111906420409238699253180698386508272078057116976137408487225979073190826562004009250193774474538264994984512462189014081401797992871686799555575828287591091819610331363866271344296353287425781708493239291259855093981165033408993813830721720004548775174961328793728052987661749402564933253017994366936341000269947004155573960936786224)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28383391819388733230869251313551976652109882539797933429549781865739499638,653316937634229389961024024073173374099937993406396934374039959679,28383418739838670274258199953674348067434816356093751712150561671953168655,23041778053986333115929757148330256,28383418739838670274258199953674348067434816356075617824856342234332576017,15603934659714104058263806548135430198488900953252599414514212309091944803486516820245,64474454409112587928980013229250787608,232516745784432502627280906760617792734084160362301865033907003367489327249792,8578361952818326610397857603331953674909956214801133302523345688471089839561751055111344601479594,2525695107773648283055470393771,380514255841628350656055627480053141892599057060178359544695264806824578030002014500655772692197862235247157214591426,70273941117492706039237519848808453824642805120631266515290291563328451032371182578046500039082031562,8578353804675028475090526630186872063664915926193725351759244439489970085370257092190357062334924,1425324858621066215574847041531787454444694498132349394152889322187114021942158972814709925152231116979326841504482182581817420069375]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 24471978408683173366524028790781937443583902558256525416065957653654912170215346392489648623756637483216235122425117068134430440647989465662043101019370116413494874973697665897854112647599369528258336831403157957009161265384075158731202796414315733189569994154299844545100223172309856629531762898474729977625375459214681732897000806942888207009437632002315108626216099608574547441619929924992233365056001766739464933481887959603213920482520749397453285080391351805753875792570527602559855646923807332954770110640599711528701143640674309648097401095155616702115798577169093802441712377203721700973439746781976301788027358736147888203468975291232827246799949565582492905157364950148534442993361155919230169547228206675097091626424508878272816975738173598865986589596646901143851134551443907917385231270424976094047285100616946602106815296609973512754495123412666498460403119824567785466944170294878153973901838690208232300545003929232333258856707387451806147050620752261291815527190865566103312831323516168374603358652681100438943283185105653671450996242143549914451232148837930623051067995956666854173163465838935900537606106930503964564972470821724292973828419184598239572491348612826827559260392973834072480404154057917570604803162480378445942961047697303573265121260550877991079563993772508840455246060611399502709762716893177872307912221696140544428029725328901042439454962705718018873480950194151457419303450774119415080191916350313985194783055682021702496369381596905022226613795629193219667212411316104335561750325426751494507083271281715861799642809640169139228924222973626493616711579865714290222457002739256626224067817703716299273852538920482837646664339648055208711171360778775213500740064855264333779223784871988140836006318211892162325046405845827085039942451898003922699082300296598178150668780310158452752901187432440629877141029334053408991862824321017807849012446990415049548907076519230942242137606075786861916307421279111481115824058563594274694865996423193331577637688351352967126804187948709453750962174007648137368847559093654275397049292591135330645990818159499105628339262163979341090621181992245407493185659884806183978367261157247824316228517452094996956812158868528488544933457169540449257704547854613526159559850107459751447053179202571682634359216324201681605496500510546158364142852517914264093197211852321271045500966513855355748105231530070529825237612060943878603046121555567481756151517028854265545509881143138542693573613782874030966176093919277141803891180057009609731219480516207906868283222867666615896571371753469044828902585376404700012556244152133522661942931685106487533962163116137129535553101115524491227706649321036068913753372381188492247816136221754358319512580663991158411617600354062246763613077900896)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28383000808003157293115761260368626316486628292236096624524408756835891824,162184315222353895374032518914072787575,1822468996195931855299094821703,3464769509202726224471344154486325274915757136297659103953727387515825,28383230020212201087035169658665419333973495929912051050088001240581454771,25962682755250377395123677681925044,25962128096456822802567497016458166,696982703330828664489175043157039804562360,15603934659713220203322903134188467046760397249289311312132638369170540399712243989477,1001912927100805661197565163654573011712999,3406927059013178483147046403048,1682441102953482770619957652218176937114602,1904778083440904444593110525794182141793011297335158711947306226407150218828856313,169494744324050642478343066551829609471]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1617967885385380668424715847227618830512451091588464878184696058024717085883854584233710008851750842956038105779544576895955332360848391602139208311846476220821529820090565966700458978093972048409523004677835154259740679071847046297021488613210468699646574585313962401337045602765842793216898271860429088558065990559344181352987051907794794277831681285925211850712833621546922046342429997254808445160927586112299716070694176126465817288505144432342048501389821521323622111284095808938057174192228851863439634762640081357956250941262593385050389805431729853959523214752404158696092106242000337120042401808823169880689624953444076555133246729688897803264826069037953614007432472742578546650113133203074801709657374140175705812062582441467147217860342636962507945232651605976099813881270829197322280116901265858168027776267142753982978901565156453591376386513910211263123095446857968952924509469669583349932681221728953358735597177682756777757339605444142746004821523030085936330394596277921845662399875015099110580897641144447981730970545264553176219468731294272122682914781224073068575122936782321808860859535083130255647611833904044092369071563904610469110457745989075024973102404585219253901098748917416237007468851057700340042446782041140742828084942317777962348797402150514066386074339762975203854762539159488164920381927593477949153087852529068624390342533811764546557742172313180542491404182719709795029276252035044011952418971948455155245690656531516535316838613727074260946554139971936973435538331282482515378226003655190965404034746979390202805306397091033062260648747346120291887563497371096192240609063919856842489355193467629887194715647804584072102837327107747140943542136764744978902369257332630672079488905496799176395008764365803507206658210437792942322709473268566669152121877022122378095915151679556813864544385578729405904430114762348374399952960479439696195719921154415459884082838172990821909942133295269081968790856152231279240187721396981131614489514468716485922185334005992271203077942015331971368960751884007154919724626417427500963013568677389413215206092506570119583335359937110419276551030250230946905621498583475196133717466637825674592758882508483799190462292479087347948075889122802986017251845924262457241763649483988848502731780338870509503301954486112922163443755706782211768605194819883617023259361023854936079000321741729027938453646586503897648797987813708117495976412175000957428938694817721569807464966332509077900797124680306687264884678482285285173512316058254444190031866649815655929037202840366754523742668446752546636799972388289165368686099908231932492438646532460249473275730149993784506429667888202185728339556604149228662827696534641058499417307074300621499537689928962350257733313240155733874213746206613223687035117983676577566687421)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3549170796562005045,84415876746691316183847136778507500598,2129479336930903436314551303287,422945496728848416073162128233194003285614884801383852695102602361,7009756080750013111551768575846377835908738958619936818857040331053030680596450345004345871021819543997856941,15603719709787537361750538310751354889203283835824596972623550765060974905249841233070,513810151120622790387416240,27156904261108635745459,470416768303436363192974367297457270629778741522305078874750534629156817315789371833706178514698379788326553774144700,365111831775401148487548094,29856974723800339790458168908758245,3464762922362603807285680687839372574860094820566765170241838143945978,28383337859994450536412850141860782106539330079984649005028855635361316309,422945496434573342670257894759270468660398068149221362699300945390,70273740860558948687612359806231000714211990790624771872645030619655045164048076278455658672244571632,1383056427794057974771404202579173652119028,15603942085788329184578577307388089475405834785425628979733520378444558494475519704575]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 17431838498892406104130508598091526077101647000391412907510946946536015350035657163038850471867742857515249721690763181007026559844004901229018960642983953221875124282784578986073971830242763861990321658267616605896622936206826785378459709421854869927682259449025375126229295362284467111089652109706888999280631128280176668257406928559905409061129691710553224730421190148108670305018501501015892561008007209140349392139831256238054525267282080264665477034345754225327212559717559399779998356809089674211818149101762600433218202974433590664362933439512383871773324599713205370904064510904020320346218837750668903145081513452472524443116578907186429932265041999420893050208049898935333545552508975621505679436301269648807770474503007040160239291370006619865495699734555075586485768476127506764349382980047047613514844929456186572754173799708274878872396538105714830990458909157797199677968511658509257478397779581647833912263541968689312723566844737599229479876801199480893422243755814470590281039763030588689045253838279885573323523910191781546887468799798091175927541012359335054624658258242755452017325610877315981175712913641974785537567333921156084569081235155362290336259066217298940726364948366018589854527419119938005262791629951890858557545182289897741690835522321228125867020703406411770997752082110286866918562481967120550891619540656016208018240692519219816226902256408417207180439193256982401997611071150090105259678967876495595049837830698115325701196459608969212058296539485395876173370261852920134845039526563280154501330731240335792905855970478407839948220057903648591967169233706764402014046913166811706211898548200834447229260006924594897335373369029634719846795246882547724090710073400278264194663935070757738966187893002802280805704954389072506642256839293557149960179177885218538951593189772713913612758890336332963573763676495651753109247596529464364621673721270565992411441124322029257846624240239882174792716821010648845912206338594414249493449319302051967549912365053691489484980053317462516199714640466699244014006545714084239028590213920180413321529588242576096056655899168102909906264434169193505227633127466781349592126373723441911410729563403058348329309484156867234142943938187056150597548769205420374931784577497155963725712601838787476790015618615035163911993584706867855777566695324229718017918205584772698828154357730108843631940659082315134071299004975886031483613469480794811071442855772807228057271180160774166399576190267799300702980046914414574548022751230592160382724674864770422817622041543987071153534252418200780997688012580468810144914864726392034758479979840795116503012897030828409648567474652184221326033899224207800788373096087930444991502221193082531700445415068735602100968545494906571503923159221602645608215966124208322709640486750772578366635297472968)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [46407717481841114200939956253106887421053305568904,51629088920236003743927965668856258377763124549848985615908531,15603719709787537361750538310751342910735150522660056770451003103434431280927383633588,37635321559668350369461,25962752079892577376412467714375350,1904750941136173994354313758672563346350482032329065376843978356899344395066883767,696978714185953157066639443543866603257535,16772076944665936863558944037448405764874747586,10385831759876343176705040727326405,15603905025985074565221852017452376484853026873411458419702037452062984929648143417037,2297839180797813474023931690702,34481364113432625427155368542781135,229721734285345357396655830,9024387426292149115675112204876121785485342576423749041880,232516303749074537589016954427639130995416086012887458550307491863725651967705,28383000808003157293115761260279423323063785094987904597457089339572043482,5500252059768935681431377388186052229405784363657130956221848052743901,3179184781838457049551477849823,85080733895756500629881883407323938535,3763488853161210035821440057064,232516304045686613099820226766142014680311500933597339532208375009810788040428,308312833789489389597867757,1904778990827893344370838976495425118610100607221889442774415270976227910366445294,37635645818847963889391,680645825918229661659851106907545137889010,2525695111019770718121760636659,20284291498607521620078488072306421,1339477687952348573314135263423912822521590,28383000808003157293130731788308871664127284473041214582105320838931431234,2456294296310046556039926988612,2466261898547962999687217299278,1904773560312418613575334221419477416264374611869406508472662287892677322945249119,33059303885337755959213,232516966532475813256719545494137325250822110188494185615610886063023299936190,3763492480381408787072150290367,1904750941136173994354313758672560423034958818143012527886335237228544777783558080,1904778989834041862199046516687972968454734726665361897512285344032039733694480365,422944492196411324973406140637017870583748732921314130810079461358,3464772800412634562629840686202238438186126329538585033076706131230706,1904773562742534365251413194406943307855214599587574250067909089646253012501315573,114019022264943231032678546963975665135668669293130146489249358356164947614609716775530587077549899775]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1043850296555275388546864955495580007663139526139937227231134200610490878416846640677122204023516875424666415764352741308352135753389638572930324342985718974637402333446224999386112336051971640336788670224782706577595311342928447572535679224793781422691951843346225519114782031051197349552530335029652190529481049488437009647012291054171462812267118916857282766196315706055908542092248649245021192776199563686984079640876846109301152398589919804814722942270198343424012218268805447299982105618154559985904925394131361463981138966780071217441148239849382206544631245895593240383474513672019238001045709155068560449329890952438767361516443346932456266132646084542431825820534210545709496537892402702386930483402396628459843757366799925925742927497386885095656350374971712806813152437281564774909384110243663073656793821537532261440675572061759314303752461673878317193373365377938680240926166581695180971068836649308149369248932814740410629543168783511378571352163708022502919128950440263446775261146946802356555208037784181184030548761754416952586183796961637341615077246880927101225040710465406739087649365894613061252410085680063919636028695414795833972144562082184015977400496227861362520001191177075431927618872919323809009176211157220679983486815302256594089716656265922511174750032740523364785077675555714656637651829279903672182278766764323525519689428941766276715622037442274060542897137427263147666524105441638236308924097457652434263641027366529614124047397865621387839007214822679847566085831696771581288417175365445770987425146890512230219113215575129603361696070895501262787698432299415082334617994019733268368294230361896248377121393774790827784278729190163749849256449169675091217627389780689577753172733386123411160253133923631919617627576029657723883383741676606443129850059570776710500210137001016986523664867715540980170541732662586938541270843160992043212059993375722236394236391353325167436164323572016495573223971639455051591933830770235093103297204703607676647358637696106514191848061006565482090076022858069842744087838164056109800165618929840304843106502554790230047407684129074559929612739645792597280953255587477302800614078263578444707158207902504389948784771430423024675943256905723931997486284586580311909781916028247831993097527557138771096655733952393584484338511940516654203611610198458667656575426782618759972632096575061128282881205102155122915686501819958332840748607395170416269103669770930008826192288992943731348596208979146539387562075571073689322096658248656160519521160884540571396683380119737715026676446405575514442150942803575306025811982525609601895023337040679811605112943337576236304551375493011761446620395275915478256963241994517767593731360065840553758363853560541173713186634905103670697961681479696620577057723423794776833225963502066659210167221180071295150332515921047264428126535165542410294722031159713478455462069143723677637705535872212738796441313198752508357900928165286406412190021054517904608834070718550984358891005)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [15603719709787537361750538311045614986598464264730020788994707486880663465755437842519,85080734133499023252970383310096318599,1355848460272973957903136100396922524483723,169496772584818048273951572080535093389,232516966694215740776962664413763899925160965409475950095567546360956682420379,3464772800412413787487696181540212476155042582197475124988633594904745,304685907117057158766313642,304671740017608549830672556,28383418766168952731223321074845984776945317483542229841688151694083277031,422942885160251421811060139070870414271168969569356465660943581476,1904773560312418623448562506174007183715993103011979566282482826103307013528142118,1904773560975417671380847378286572002458629102505528904045618697520521577914876201,10304702155319186526508251350581549,270831410996936421761892654,307092691520710050530148656,304670559426093387682988337,2456277370315320078335502729522,3464762924773918233758113141744513113273312753396941531911936401129781,15603719709787537361750538311119216678195448132172333915181489723045694709501257793869,696981371100481597020858298937996871647568,303467980349412797192126801,28558900523671824005078462306894162,232516856266274192127942065457670103492753726191841392122312136395088345350526,10304672454430092307594128318251391,939963325915015088207661197750950611470280885160526208,3464721778320697911759488086638629499597310126747486086154187491426698,1604554069186609381551642427787,85080733776914257448889284761886835085,15603905013320535660733992506293687192241885904407480759251568544329135863349493285268,37487135018548069384600,1742394607262568984937386479623791860793755,307094609675629017053282717,209388686248229963884777677008122692892986848791831036626831601335542424456567784527315372,15603719709787537361750538310947535270520876636431818725716527325594634588770059567533,92813650795157378939719282520272083078092478661041,232516414177016087644280011546499461586592773004149135561025429293580258558387,224885735786915266647900600,270824916932271175287980473,209169109764028547329704379,265995560126486714467402175,15603793845676536854956074409624840063254217317310028425516846589357833570891407999425,25070325999303021796384427176116674,162183666145628870042725544627421135300,1532004245364067460947192377166819909048653893622996548455421843152749588098588166237234348485,20690553704102861487131775561777611,2466271567593498765285663097292,51628672045519331568585823077559461136211782888229215126077914,459410260377588336681730523,15603719709787537361750538311119210695175038434240359520599999282515217182092828033500,28383135660399669823084101159984990939381125526182022724093789320321614302,153191160533924073321219482967531864365927092909831493438839763883485877754179630525530591,51629088884311197372106373762221032425972350714441421760152032,51629088935201780510196411551261991064777862671125734855983585,51629088899283916271152141433488232615942491180061536679805410,51629088917242848390674276492375111840360176925593635767894499,422945496140316239891887711819408952538602517340009177914207551972,422945496802372276862977562509761971164605313255851582188000559589,422939670867228333916806120955939296117276891999741913076281033190,31731696813386354180583,37340155633507915416040,287751354254497071139176937,308310325320560923475395050,301049538270257989645091307,221258367852090647583965676,308303093242002159461679597,259946060457416992473530862,1257880076069948437562737541615,232515420514335831008475386607251904295693578647704538578807786622089155232240,1257898213499882300444222702065,2812717047605735539791866282482,3464734948785668812152843464001163054887141670255951549259522971189747,422944692891991427213557458574364860236037034786264937901337788916,1257883702847082958498436792821,1257864354426267012416873906678,28383418766171966524705996591869955442477578194050848303978096640763281911,3169280050826692272139925963256,3169263123504034425896656486905,28383337859994450389284296194780167357838877687120047992649110600540930554,1267801728500530172937626370555,10304672454427731124352693495120380,10142413177600879592782470374507005,10385831759876785952599403114971646,370025925411830667908421553269757457396192278436599459326404882655088537190911]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2919801289608852151901026102636337763223606307152432734528572681718984815478387458758871158762302777818941482455697750953579785146960849500869382147750610115770499185884980702614464832766592807735513257720264211423887579644194928410266022086924428554303106978571201173886582793722557094273354368876457432200702524091621616542716470673337807151733554046962827912102072919375652431826339401260969842440096078246084474080340235614146620345399557970167500942404691828820596677382934833372912018302796252792654489962757756199713802056719137320036191262628986933404029162707700302701501871687936815413173857191015816406370825853317977071797762841248440082337551075892584025609400872694157475654842916135099666258681811045922610489895522385934596158940323319134025842763020018825328486592628756206967748898468411050262025067443475724018300877337791824444044916355273439136677583627965088611972321614714721843103685705488375098006886474137722510305862786336493257794375340836520487396149948020904808633963211517876542755749272195540172260212015290786905420301817665028767765486963424814726685669562778171927874666949507369306165300597953105485944418967603248912446698631697430727542437303564936959505902441023445506454212626190614244777011307150068847061643502756828870311201321994725322645688235314234844870106625818696454236861944753670628391339502366037232557690958709669445816038510085431370329745524051816982180608989383608702862598095433690024358361428175696198535927996289034667700518887251059207870897767536362266078314087744234552870863937988829903205506467650472425021676691199280191476173469869063135051081547817701129421345245561323137720616268228176486450537807492517512466984770778000697149679679732137388934548025264727011261750591738668443885243861876106271450690889732662770081161429963744789555562486760703731473936987054816534743126527617377918762654624519471954408562221059808533277411447411909045949140728757480235944649613098169841232743325328873438867691181358831302499604780287539172027399390784279699597722790870968492854253416749652201587403546185329795558038367829038725068549626632787940930273176879919514608902197722480931932304069164774205712093067369502320194514081519787000274196943711169473896701405780533041994547973053264825646138471352710277475259539038853111930062403338548009475180505319009859823233564226617841275992514500231756704938583948219323086298025666552251577332199476556224143665465447924715383681187609448104448684257061682140847833918215900515261826008506659012882623240263132873928850113253261201759239621814382689555865929367361887199159270228951686637027386605703893192986520500029719884852111741198893591674706558168643293356072950845938780103021817603987918551865920754794114645295066947476148427286064095457700156098032263903591280976401706945258341242507592036915640434081886857029669734484383055967873805847391706358203910786842470209329941977493327088643350623207642649385317138894268620429851963055686379227018664746991259721385800592900856519686174083552526450651655917113780451949366254787462959812634799965479047069191992429781649914407944355328080042541792)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [10385792168770284481455795869630976,26043881727983312981501561618973185,8276074915343750101992632363336194,232516303830007039963482345982247558893875622864444445082753025278231190618627,10142403264407387126731452154266116,10142165521884764038231549381886469,10385831759877228674463770556154374,232513542619161864545204316245305697498988235366254757484947869859261219815944,232513542619161864545204316244209035965993007510886350356548214531310464745994,253908023169185266345754480522927456779,85078786784434550955072997396774306316,84415389889574636852173257515528241677,3464721778320697911757295075728592079649246617704453956677114308510222,83086648671658893655237433166733820432,658865096222756314784053004264524372427282,2047372673341429404631597492482462769267219,1904750941136173994354313758681544273911711624120602421667569012435056357040931349,127827007803206873291412868636890528887457603771113219776165433093374437192587637605450262,57423921912040571678829878820490389481174052166818394062263800146106155581892287937589628672877031447381147861528,1257893376615147437720801002022,3464762924773967288592890030984828124452669563756082708424332594299432,28383391779893007459911035490600116539548203065196769816860000322052866602,1257893374253964196285978591788,1257893372925798622978890547758,3464762922363118752729464005947117120998486269534130309922646433645104,9168609895973645505203130618921524,10385792168765562006875540051247670,7870416804032448330155025253712440,3120134565952866731357241824390331198591371510589670262477914612690623598141063738,3763488853160777663870545052219,212686865177167964631703080961106035268,2545513032424336043826134106708,232514647329971055716446353572213531393993120459869965777429336067525883904601,307089591692840209402741338,29856974740725743986920746115449436,15603719709787537361750538310751354888106934540482079038014435473304610697319341572701,20852783340498275064686309718934111,297428074212398826846372455,232516303978286747637147139520533406160446008797108194577774795595192451646065,28383337859994450389284297291174031524311100900733974480239720916392526458,9343050673605217109264567979403348824337679015213107724932,28383337859994450389284296925709419210791248857246623428078372556385469061,3464761278867503783889506933600783453266123480011687544103817882550961,127827554245529961240099962402426249675044377355014710273055357991452049214095886730052313,210375525024800368884138714,28558900523671824005096063351309055,3464772800412413787488061690813912736029815095543235748468928134693633,301054999299234111460885300,70273840997167505823930062306962484242287052545597713475272895055068862939032496539508644985583879033,422939670205163319306488910810492101672492474398235785323497833383,19797979183146072394007623774651304,232516856212382278799088111746922364012406180417943022532012643010495663490046,310731423893016131774891007]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1040778334871015545776523556469606892417103700490197346928593037938412307562087735739157863352998849256044194766806314776788433109281192226450146595041636179125775671579771410145332903156064840801627914806741394914693797245503093107763855736711256620361586712910449487791758606529444507627646815750491615666313308667131358230221862789305656751845756190199331948583205038248879826083440302458631339615884837332181616290297039056771666544752991416915081238894304895884567389528415879437852974188688727762200126954550012925120799070615601665927775660800371448280150071134398417766279292252553989772008031421935997475579256284178875357071427637269715373290880864873639279836837531162451200172878802426802046321958799774929992893625380806175315329359608444886702361984196366000594408360152972652450257350275036300471530239694788080218530064152888913515368610212335844941065340682674956561941674085739438012889779215976645027249641191600144172615220350086010595841047955270904826958443255159945308232385115428420091880985515370077832613601249160173848108412527433665636780915117201232302526722116284033918746032784244487339871923214425869665655893366644550112166892187912697993933733502072836665228779571726912180239468003326538926730288226840186722233313381675059220056422838345011729352487827081947228509634019395652949811810586268642322402538534604573300434133831598838255868057786102170668180379760330054831770575928599980455595287294101488132364012963917573522806320273078136893297897107714840725164266779968166914266900749426475382396159420984973217755941179112417617319754888571260042816966447128805109251884800705587565644061004203288593749400135218027886349729544566794296585722809343881270271678618723805014182163477928074709459572111109781320410291753745401184311793167002404611698416228484732531555703602715458001415843103875697344521102746495393407264076603510392916247759152307667071324551704422394529097141561715655501819162441773970427619848156915092486814845880560032754483748277874245830065095351265257078176936225369593679923866517222105169250917835496944560737571549269362348412106785525334447672179259729193200439878573908025956694655588311596852825708918663404227397811303741417142054529561337479306312100495148269374391236236751161227763993157578049036729159626397102841569848303272018239295861565262685837010738699734908503961783163500843120467731022786908097066191032871939280546027789774943823442288491710237132600337731466897527641504728135946233278604949938164338093847846608999709177327686767764293907488276986129142069531058995178633639143720393814415293417964713732472407684379873342924215952662028492021051317158915634951749282763575215280778396415164936744222188346031179783605086027896856145089836466413017727106519445757223044561035099978731599125049103672236431929656879173261617418575601970137239684426010582225040823284196834849648942960304838448224787884009632392780608692946349522265144112834918204360183572475256363394071283592563021627588559513904539250690858090546199787946653356169845003251382117344274640101558774164673442823165484243690)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [307103758792315214134690817,110348280337824833009084591246181799307020939510871,5709671415985387303434368606771769558005466211,37635771855846526403786,51628377710591225501280384620421399129942929003677695207195855,1904750941136173994354313758636640000989616032773691288820120484503518530427372755,10385831787687245000189298854511828,3109852884902137712962876294507,3464761276858046495060201031091473221436932021251280935583929758303635,28383378321313443454305186227545795415928757324864626344909097427467683220,3464767858876275779884369650968203450838951952194743469903383152739780,232516856225834272127289674533655009581561750116801148190621952435895049045453,10304583298561663710102259663947216,696982702600533162113296851814684260582866,28383337859994450389284296925709419207467935260966248485641092451210806739,316484793153544080214916811396897355914065984160964320418942965145704853986875105168208455582710853208993165566232035,232516745797892723478269075577561213149154510899443888785428579874257224254964,310731276336884400251487733,4715990916541387781549193473832771446065359415028189944713589370671857337847133637977693024850299329481754111]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 51920001127052817391165433270582392664288578169053785531653897243260745028968736330094228506750454602068724708817876513947475161870922440868556755175361164642096551290530579108628680033186660874731983733577562765332029453780461971108954578133884692609271578588154112183100319374361553618229427773053284047723560847931813913675754148718406990592044863505800731582162663374619579506710185630232096237897283290177286718580998875140777153666974072007164764339526746337598518529174899258133478429026696252623951935513821810514051941437408475463853962389724843453512406136358274653601067366374269600645507082652258512735532945447813595043373864256756777675232428190562337790314648573681618930469841931587684715748638508353482928638996824626732032875994789077637311259571686964697152485394311788618562156124112449514434389279889764906793943352974413810242748043614567827195495820925425265168016972002477447795424994688539508461812448389213830377304359900866233164753634974337730948259353801288360906160444629584155574914245143231900561979677249596694365948714170408569039430453631208592942256675727067029464103065834353114963623014527722428191012346998520188050535495309951853270749951000532422226583914383017552268988175476209304663770294012373390465438243040624734085693570801863256481281235685534838042030415630016074458559503619322535024860355975689635706440728277635364802359854375447114137473316620333696693533329562119250522235577804222618951499351248188340670219927474210268618052751946088314546524593848537032512267779425288073749606166078612043737279496781285370766995043382118805163570673021626967442164738957451393856884416343013105722839878647428543910186847813882625718711866024618212296836747458146160617817980645532404205732565522721143894592956421259104078116715484634322816284059969970039205770648448911280302344893563633848580910271671009579786001521522463381147074033458845749143621874152925687394287455187470790911591070283677679419524817864133682333177694071837563920383403486497930398952249605711784410144731425217831019868836121297456057190671877282229611460843123258528628247054332266371892299090179749704899734614862954339258338574827718409183979576089551987189509212767794883353556399642547497763504450527562240280448929004179009501505592362943223917647279197851690576866335536644379078668213016753308395167602160455171493617890657473906498397773107274420365104857926094949866603861642107837682563803828036043786755189045339062683317300343587060356395182892998429999459992139447656008274081290557814110445727037091556528152580355492762675673747100055862417577868864444383909298073147148061790953692591112048295604592802494906543196980087010576965460507084480119115252917449281298103852922154466388325362095261318568047443955307119558982084699691754152370284871697024226001748764020810507080753312148212557954517951372279550767884329144956596584772934731294428334976015339512)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [8578235628734474761868375469651460052694478515670522114276513408134083422707528426928195810575954,1904773562521597589148068570146716112013385676089915066882553161357284874572973893,15603942082169274660677958904053280821459563597931893335413941561758493452698580338582,51628377710592321761350968273156253552705129689617076839172019,51628794645162600839694491745321633160946472387358989814253495,422944491803960752695268375594505617371750708724918467492710369262,85080896313489654871773947971519694835,422945697694147733505709885244268850256202534430992800827407517684,575683305448779908435942092242647846356844227452609622089010352472392556128018933173797448853967461992447]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 16231962396668693669153670399610124733719894033437842683116298333154517572440848887889591797037999629724183426528422896038648649099666207000377415262680625921675961800659070837569672654797406038278671512631016652406696040428528730750985490029347486033605680181471140671921994530916567687794619300683453393287657153960363889904584798693182887720526643689624738364871151028828637147970445892856979285112371245833020531375365522173060660698296178233817445673820147240403631755547481249660575770600740326943570441466233079727807490768079213381078428001249521128556217955865969719064676774470806142204078302223274091197308220715620690155354774357869821306622335553871449341418228439435677823287895340452787589613354036405619987129296468750558233462979364585533030436855951103611778053271069359059326323544727309545018069738701093150848523794641742191179140507624623811497921820100825588737733067942922393879741686515240910329315622534118945492666186781696923920937124002357282221863792781135346575158651369259698068725174534472772781030904394293235668042993104289511919673362855194788198120568923113046105980544285009556063872610739738898599153178951235819126338177216161079096043633569472856172822591313112511304285368423663679379925194069240669462820015442471060559642685495311643926108545531465778642577887825283295224494924378261146492924873159370069657643381923185099505654167497103034246212362513255992391725428396095224700992474784542972188668105483142297563312893760328100889347264046895121261408884315672723027450765831589663372113799056174445442670566588589882271315675308234990062364928734485041144166631148545157701965980052911422181517497726549750236664777374824274215196194733933288278662075747581645071081138221439073134196705338368305540954216941741189207510200953168428442022234258462003644469708704917289334161214192101766703443895097903166765176939017436962384365297853015191514927557784085055156057512329518199169321840827104548158012724568137559370363788323662634210137039696678919479634330280186244798012616123125729183883932987292431748576296040948001057612397011554851515210171741130332821907731962383979795806960405561473834632440315271371800971008454762033891815436531509512313658257522551948248159442566533969214483137110320883719715136163310338592214508368090784054397179245802049239434182364762898456683078979868723126146509889263658164068781631888743927757973379250126347585917029494335266822928602878891513732855697686284535446849912988520321246084544783099981004514441435839534143876894360770789602572663295601961603670544412135531206784411050412950505116941811796293385720111134104889298523281038273454609614095866964537175236305042236728705984589362459800066100781209216257018906397510247696374119143477455533251858174197021641929015818996904466085546695989690021528191606498014828196850566204)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6302292200999905456699265700735034071707609302048982353964,3723878398533872721526152513582,308310325320560923475494959,252573441568004149662038090118461311038,299841053190673176907663430,224882634860178119077840967,2525695110135119783458046691440,307089591692866605199050865,18824027328157957710540156440856719,3783299521305122776650426042561,6302292200999905456696606433417317542058198334893735200965,3464721778320697911757295343495447416343598067904792068320865026590918,28383270468361733787101656833229896794262894882808937241907213518125320401,4558181610442868949,162184639800304491118001782496171542744,3723878398533872699523303000281,232516966626824108060360481774402349649152871556471511597482213330704336341210,280497946928776286155491550,245252951014500257569193465950643177699,297423793991242609478191332,166173459780906356629642006788687612133,270826835195344703128062183,379619974628471217819830504,28383418756295926024862122134788844920317107556515158605771541822961535209,85080734143383199721626390246577948911,2047347418577496177410013833326671870904561,308310325320554328553408755,1742394607262410528612357950948604772894966,31140950614475461445879,34535710009978527074552,28383418785915008179273405716381935766782071541989764896918136273268295935,3179143669062061910571241392385,28383378341061707804588117046603348908014736709945873528967661575545473297,19797890041791246993900453969021202,422939670205163319306310444957209947875590585062982903999394400536,4030934966409225812622025065943474377618471965280715634811461259381017,1904778086202304009397007325727152295793086157874268946661805311225992229803706651,23204007592447390921342438517295389,25962752021863252519130538968074526,1904750941136173994354313758681544273911711624120359003038136143628166234380650783,51628377710591225501313053722299099292417769875962029650397482,28383418780982511876874512474633054736092025945172650671428048410435832108,26043881735236867899202532417653046,169496854308734179446474776504597825847,494463352555142944209488185,6302292201000083878999060099398410256213810479735830923771,207399393302590817316156148015535409532582100650127308486294747821257062358139845419944444,10304702164988673973479291074103805,3023906820312724585358606580024364452504318388584826652044983664722042026128755199]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 82371147451535367142746664505967009202593498881491417783827476841443044309602380690122939852519199375314779120129241642144753160142661839412008237484300477746152929968167566212957841496136629657246581673303500460307726195218579946701392271760983167259757606228634666749654846149843864924403343790887372445474070711646128772419259623281497598113309464352808528570855658137404152994114990747070125231647661895306448027804005661520218210683123735411074036889460284593286199855370560748123439848547782726886063610234654915011798248250027856228475706525635548846856199974824103857670058732305437159985449616654292371325542984173543241596846452548497852123819320629436747505350282867802725923223370697945576547454123038485902606135607375333467136246934596717560084927170365487126594268598316077232961058704579901796246666458547296875436597148621183383322061499787584666259475941069453809806738966792692803934390350508745973775632445795992311263183437064796216552855729736902035717231932474124785150013231035989888068962178639306291657660454355904546859812425081158978298963281737165940361311985530015434494726313487726316176375948533305464241607723675268585708437174318258838357153015323611724866882875382685118974742629299990582844643200014965911165562804744369020063654017877833590109561558149416998425777425603658285713950026421296944415661014923064289500194214568626093245009438135665217492456425721806833830521901908668267834556467936297862742128756838213621771145433065658121177849611730565425026805970130068676022311450720586677090397883512461414215168572440350312727311220372600101435050244272697557576215067586735863687894881342854784836835323848346463430114532897866637602373586330781543352416199846242909436953436892348807463767792497810411778186927635923560338539724204734389396972358326217735970332062070039388183555088100475556099817392631633247848509688729975560619268173166858857818913558696015543132356070104322216230991837698420774459857656613841379161578163963336247162658386651810029042442256716198012224371408812079393064800979728695405415588742228400480015404455323871401489423323347460628045128982121919900449365676148595487533264062227521230915799054181901392813122099826233939159272125412736322600230663055645878847233463555629769213267362241808062502821308236843332025909908605491785871014547766428136080558963509268059632678192300273059128233659479181965122240373441207739229117165704726828647017606801148214549828320427996606093304097237901924305303424074493288776918589539922163487935702513818827105009666766668910428617124556059323060410575073148896756613979392283519015333202111362914549498079517351611556036781450940137499125458336388390020554933918974034193127889286754995905225173026158703750415406531292758752765166508966746721054573381882128170373763843183150172814407857324005396439870108028749274920508076372648949560553675885904289047206543472954813332635865443888726719433698238150241273731974535488916458049900463863827825438797595476911563932037754538965873217446897492106350193792970888216190126248)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [33832327020622881016240913838131712,28383405301005160931986897100877808717664617210519963020556803242137144092,19960000754931576289883107172829984,232513542619161864545204316244209035965993007510886353984654073140084820101922,769322778442371271569653452967209358146276724363414404,15603719709787537361750538311021119004649116153919132256049666453818605103700479462284,2379065194834043080646387520334727126471907218435287078685718641470753787572308906,310731128600960571384056752,1137503542844043086448464904137471580765091573717519289,28383000808003157293115761259744020316050895209560437390973094555719715772,12489413770280078237580913129742917022135864261,318456628403427540572113336512524702083791003313854612894984318162098010901451,310731128312659807428987852,1307930287967273991457663351448373142709276486620843593195055815346560547463320654502989581283,159656362607251299669239453841557127072094897852920389608620517725562293447808702005300223]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 299249631564403502094652089809240464574214234758500953103115361930910189914789537776516908791753423726070043784126523048715817084125804184203518471576222495637091703811954571174491995608778318404131758529224911909392864107061797604233922949286581894837296035180058293979607717863366397146654338996892085962746253242803446035689824438852275513886375112542328947654991916454974299551485238142536508279310813236243196954079506864324480584577076438047382673347764451778964867711189397007180035085496873368604670002064823572389093439637779990099751618396338735196913075947777775773866544718377175225530929133998071579558228199248597723077621814674442824334727665876758520594304976379736931364249252797452277627073032664311831800571075815262617651834218220307425579749995364028695786937399468130710565254458474278016976215587258596407697245815545564006910526833391242296038411015918082682846415257977576184568972483719987866016936084959050347694258507111140680227218411226536734532209810789774025921828574037137048793488588567946502131942903250266666702831499113952926438234538077172999810969791427970131307984376178319569061014666440660295219284287462058396805213270604803192460802046129664886192166948349596986497125381795736342854495251300524153864474980273220048754202831172738570282228626307169917865293098627566330929780408801648174993171114598630954253500192526495678632080722605878664913110715869389345086460708758517688463167642217504817033940797902967349500423266219775166184106736233889575982599448302450517358101205921585904635841931559132317985884528164152782873376623080011944283020535518058444016279164785204495885593113268731047798776567865455086156080358346708581418101673398470397935217617332379012967762983457324941751674603212490862183674281550487554641257951590010051363044290239645027066938938692622444700368328247531547175151014245518871134617954808708238379732128280296552638572153751436377422346940649516122293274740437620887261757606354052722214024833851924853771208747748768907837363749430671780906210382371598501403692556542443009658019872300856439025845391447045223069936961761300742019564192680578026695134948267890798263522058010397923110061361676712876131555078494395114325319408148421271824374706802637133415812275892824275031888866697136707272460489162904406747304158788592608567077153109013985608950894940625533323167801178592997271593296687860584993080427692977026338772527759893264590389915640298769367298253697982600930580793934243028584858167549286474165495918002838468384895399532651329142940738752612923026100112248007907613967376357954480355309985523334395961938903364568654881289373589451426736586359185451231501243337569000443205288540718395782108526534182911906277931864553119797039300288418778096429143290016187610262472873619959156837622835199755873507679774754670466099821602173154)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [14318407026049481629844376046253218470037212253,2436534410725430152168987217099,1904778990275659268584526004899035767204242826511367639977717245238340653950094719,6302292200999905456696606189681779087238300813750493433218,379621450331966111025319302,2525623776427347999349089095048,37340155626906278743433,6302379016025868685443376639790476716861460542527326047626,37634745028553745452444,93178892149529215638131544057258543026812181794205,769322778442371271569409935263889048735128746724347294,3464721778320722440669435011472566246795256889997245492232572508229023,221258367743810719659052479,10304702135969731774100334776143298,308312390509119293929672131,769322778442371271569409965016762395270767365418044868,3464721778320697911757295075712258526036912814812908313566424869359070,127827554245535387558288347509831164111272699782514090897772005785515713883131757465947647]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 370700697648339655329730200668017687248519391134352964595135513112009968176970060023215029357660099516616085651539422341755807003783937427384414525611624745136893076434634250639071542830961649417999524429970872427625573677853012828875436179643481789514688008735917217825457149891377760144155322004683061950924211948500965596086223653946278324225269725411599240157294738082000178539391540075420207169524059047522006013971527853523402827065947895816977523337108339545958775705697715127218697160194421666412949683544747586119284267095404069379007966296255437587060164154866971030674685468528076432690360953925155129075219349370531268671761424114879424079642321385599648747315946927801767758242101813075632263298002444707212264305373570812214065332253166396889235578059102339397130628146377761578123028558039313412990904740906091541414631019775643725094868504731180332167496993089277027251836922098032791079194944997726167803904916176829121814118870958423151649354376918927272076954351015590950352758588492676109550825266217775864776245103704092551139700955581508829495804489864377560998047530930288632160055148209357613076792960150016393038466937353610152678057686846413075673758161769697748506755948520453820466073746894286969961233153039078057293015578219228837511651279567981970749276410519243639423898775732418569185261622818485366130356106620729214652215103157205887448687961200761855813299392320674373834038154169190814083180592868108340762700501775205570540306381684243428299298518356729129629512886495567317228226390734318466131733454643259738701308027689073481821352430352135809647010283585343475276195973667857603721583589760119499867943647137017833416468200827090956850797061637492047782927068348959945768553538188325337399410403332794131855716031844872197518238135120406501264792457983339114224205671365251813203182883802684195264532965956831208075697160829832688059141375220894182174346472145929426156825443054255686546557768608646437976211531239593025395059382356561776478475886179875631948273540487873313481040221173225774656296920622624345517937599045893978814070412107792395173711997715592512816097222780090694349992492380471876806977170095168476001096027682126186012855199236964574718229451768778717586868211023897180432165365847860522527948909365887884923132707036674632940564438975594198434599588150943295699712454550268099364270986457762603950785836059857572776575490610525756388299565694480449041834798638683486109076791325767582375234855330379182075396998206373380342351515476059271767613310422235044082625687498615519799620979654305523884743780527636700515363751101806680388256147485909617919420712433053374887637353189623325300832421449583482630988991380358007034633126172732457619745347391466764766170705128287430797177179204974721564779454419769031192419348172829280841795686495125843450080830273038915441174246410300340307656)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [10385831774383895787981550281215566,6302379018583496550772456746646925174114955826925207998064,6302379014197564342084386460991175968301640650374201134705,422945897874749481138948786360235251897599036731158971141053140720,51628696565447985422807559469567946532112352293922485782367985,6302292200999905456701924156696880044326552028651042295538,6302292200999905456696606920264524662792207073569173065459,6302307178469086253544150913563461964787745141183803739892,6302292200999905456701924643603469594236337512895503847157,51628647525590677892786389138324560469034744507885158031871734,51628696565447985422807555481883959177364733582501304941334263,6302379014198144210462203828356492318671746130220183113464,51629088884306447358002357202445972808989425261194117565566713,51628377710593417887578969108963256198193768903309509289496314,51628696565447985690432837399551921845071493398130513931063035,51628377710593417887578965121116880802718963854728723308662524,51628377710593417887578965121116969952535679696327953666199293,51628377710592687136760302328276158570861537857992621042880254,6302379020410373597436085394401531215010309601495123676927,6302379018218121141439731017096003965935885072011224862464,6302292200999905456696606920195172215298374641703803866881,422944692793911712598140571639429920301958536780042016124612562691,673062992322083862466883654263861580159730823793999892733417901829,653316937634229389961024024073173374099937993406396934373234593542,673062992322083862466883654263861580516272063546370522341783981833,45169180348123860828664740389374689623558627738842707437305283527232507658,370031225953025003061410303162259686151744416350737326668036075072415972544268,51629088884306447268777596342592898311738053431535502929874701,422944893538471819270026572633927538670972460354287856895531077390,28383000808003157293115761259744167318032999337459938335413730740210388751,3464734948785129349777215845055392556070211064452953683885763800780560,422939670205163319306310483068838207443041421359833009048603348753,422939670205172299868987110312965846684178482052775186141459435282,2466273990020272877568820826061,25962752094399687247816815367081934,28383000808003157293115761259744145553919952004447537323209335268001861583,671417487764762656424728685081304230021218238241515328651247144912,671417487764762656424728685081304230060837155792221766323423596497,35450833958894656310176663403730536768363081582871336076276001288211058643,28383000808003157293115761260279466902471811061040541184369631859582095316,422939670205163319306310434047571172035087888163943218852377055190,28383000808003157293115761259744167334650215454632689151718608177748660183,28383000808003157293115761260101017377428223428098968390163849762841481177,671417487764762656424728685081305366004548529075000382071317123035,28383000808003157293115761259744167342626719452281724909109385887845634012,3464721778320697911757295075734044574185901804230286077260931323973598,3464721778320697911757295075717703043907647833855099766129220685451232,15603719709787537361750538310751342911100525921105740600585002858288936845141308755938,422939670205163319306310434048900400347792708091543915230351249379,232513542619161864545204316242747534372223564470486496507974753891728874426341,28383000808003157293115761259744167342627287399376798999375144806488395750,28383000808003157293115761260413293151730907580258131650780160379740671976,1230497555377892175612208656209106084472409992377465567676007429215045014709323564426346319849,3090491791108113785328807652228108190485568354280699787227915039800427735568666603,369129250526455637861158029788130426331093553294046222171541368538960975810540,3464721778320697911757295075717703043907647833855542650145164139352046,2416734624242149630103517417456,2525685431496448285460685869042,696982702843813119293798148591810379403251,696978715159895061379691312425173833928696,769322778442371271569409935263889048735128746724347897,3464762922363094232798252389995678794418128385629973039820806076420095]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 567385227971824186696452607060566046803716217613739652380162397508394127074489841752792203768779060967506345416754491244494776689576356629947716152041525285864733842084013892935431076052757440282009807732650309516586321177696081919082831363834943828300240687263840758833327939212681591982852512363494329603184538153862935925418436026900420687525517467008344284623351229919903884115359144240098674745000460893571910254821516231052952339939780868001039536776804908947466984103912414392585416629726288280148278039481285650532434980461115286438780034742305729400957797794868647788641168053920996972149961998814515987464398550868031445039582261532518296951541075609042722445834186353310353541124107369766627130748385162056029712737728223943098159881788458858984012703411355620918202803486170659517680902376363538115817334881548768205330756549740539734730763964085500600781217571337102488907673037502078117570735611583323759684060604044941462025813357904077828797353518297739707444663285665923656989456260212064542769999879957389489448663686173852067526635266158716286397713670108305836369808662914943077606199818381586364914025926407337830887401274899889891741352898722094975543317640553464281220727759514928405059033103102368323360595665367411382370298150583642457449513851182473284756193074059163092455374772895804374830688779574038727738472487232843234216447898665978711597552454821196405746675098620431545626028475402656000837173860608288142255424514371186094986143966789933952892035938115796834458402950256702847182883104813967441421968019912619796404429615012175059709528767090501530957762928876511192719785154847088094356787673289780335953654394853621277799445601358165578980935155933251414882656654065204735353009915111981225144470040352105123159021148626302058409843435059526500286470407190042399210482893543884780194074168723454260892600187797218225751898983402456271796639702556976647809411667102493732842364343459003487090059555112381646283328543326912108923064414281689765765820014841017960184769108087781601461590747688801844367389303575784647472860221959324965304027755941890579573388474358076349974318420517352429383340085096434841449945530608839424099038883096877806813325162236004554719363068539672517135309542200125620909289251152325935446009154652030918056082180709453476455217486471568891818784139504545497615096493201255037770330474656256052360178259030095041928128167956427777017902591137546686957749708643513299352986920782443382768957608619589292372353857630594695932710134641887244090751562286197974251168138580687392420344710071541375734838805041628822425418782782270841166886549609954669932497123239457496301604928568686825799571964595064349047903993081991270240609404556366582463382658533080175960886748295682721992732252288333070863087073453730295241362166348685582463135063933251934051667824216567777779984024271922391988004790816383417910508409545365841253425255623918895749518373334751060465201589177766201738914246802915596867090069683996990518799336823753481738742443342191668788974426509790315566090005844487701603847565686059013640415821533112921152060116321056)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1257883702847407281449993228291,51628377770457621078880745497645466283592434135063053187600417,1257898209957242648199701647402,301049538270257990450401323,28383391779893208915668802626588957065472595432550504103896950155198255148,183030554718511271850542417856341188331740789208044451430347335851407982851001277404336173,422945697007493946937975010279360730736058658635011341876263309359,33059411797997385601072,3464734948785129349777215845093507504235345620143424064060222444851250,127827493537130696695003727861045399758224077979739696170534453059322005137131976369557558,422940876193427025596837218335272844924171742967966305206844444727,422940876193427025596837218335272844924154818006491700398398558264,422940876193427025596837218335272844993507265500324132263767756857,3464731657776554193689290626423367202223510061964148059757032562937917,3464731657776554193689290492602555145618864435995151387465465488756798,37634672962161467314245,301053966119330832481177670,308310325320554326405632071,301058836402119036642316360,308303683645916501410697289,3644649025913053013596536557642,25962742157029449979542805238566987,232516966586384188059634522082401827051299172995836896860194674142659254079564,85080409565416877609771543265702498381,301058836456188620181393486,30505942512520507894598563736080611,28383149140367780506457210378311862059473118671833290800831378610442916132,28383000844208676928085063203115281811040982897304956512189260993821331750,28383000852438007519990884777950112431181619230146473318725165952504090920,422939670205163319306310466735284108321515403077871164190270345629,28383418739839072008781238419273119931791884194181870258835733135366214084,3464762922362603807285680509395297367353571214561330685630066994368986,25962603507745050016952017342157275,4314014406414307530466028724389876191890264623009569504169564929184225,2379065197926456817965378394757805120060108399125762970358426816565727239078859238,1904777181576337190733377591772069646606696905531842608073452095905080365896618494,2218584417930354284945876242943]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1008328572839090089944728482983838539628965284177060020599236300437377733947771564084751781771115463126154160487716946920963196831029832441129296870958018566743554551407793799699179138303767535258630652466177951338527653647958056968100929285138787686634157681600343591091993000109786519330662875435641150091503497016285188863925872105981320627920300353237195816343586936809490074176112660047480592175057604635298277429171218245694675566128656042499748673228015645022571144252725575421804603361146952666244210686112698818684080899509502365643324078179661245171466750783339066142707751612151807998905862417551319301203364431564188709962774584650746465519224207094200682366234691182950421598745741931745178632157920518675955146730560555373570896184235719896197553905165771337960840198275423668133744795468727637335866931742421953800156415599481158691921334439137614604096542512600344709287444080403298938045510436719874591911340263081726545185760479683304429435527409223815955286617835302757114966784409273104280618173454573294102105286635872854893783012377737873814692874097535936120774990236313329178233468791087201054568020763375347132623078861370445395534820177958053896236423595469468564392549568303884551671018389777303596845521051480121882534510586545652211502390101700653314602824125973819179608676145675014025912540114269912224647500511070967170922470530772450947796774270131550144973739614588641890596290319017326085404032140813380923986011560169241298788147937957930936350142902314313454434457824086193227772189653162980387566629224804730265167418008696718070151804878539509730424376384173413896976603971895477921396308005050101190106851894015173761382175375558262045638063587375537471070138869253150038775698869413638924348931538443880842800355451314873130954096430522347522195121536059828661933688524969468430624996438935088525489336057907318330180920713952855008081845172694574529659359682837268841900523866490328312957652604724668500641039391452358983110598989184195034979030711636530269926644903580086899968709923503332103576895753316198558581855518633548873022071692368141506025820019831977951616760373759963375578188236530219948106048250048001334480995261576413403890444289072173573841192960980836759134463841167516453546414911756116836006297579421401592242278058160694664721755066851026472973453698096219123976623436303283233954914816538408143639168575339445517051186347873629767474220929304835671093272052588589483064162513667852586387177794128579890071679445195853465265074022635649495421141378100863020768830512134966293357876785926433291475075031776735281515736881530741068048515178896291544405516828125671469154621336904604642982906815839082006859658678385561078444051372534803808080835933286157479574889845019689064561377673309406350868400424024595524626205819497983641341080388362337159136205150630920359315616369519135714233301140221867842881021612664893349682853422519933001133232125582802812044893266716237294115745902591161175263417047689663874849048317)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [422944692965566190644300920623109510818389390521854086757443621383,51628377710591225501258601896396985879091235727270396338033199,232513542619161864545204316239824040377712246820434225752616318244204623057457,308312833212951669333348953,696981371100481597020858298937996603216572,51628377710592321761350965613645121011529411591355008048616189,422944290936729168852956309752060129958069256769207976607836197631,3783299521305122719464814531329,16771870052986848982499217930693102550410679042,51628524925955447460551418253817485952652665088663756217438981,51628990873446097569692537507675619218994071250779086368199431,6302361055265801680875159635245852543803274114506035221257,422945697718667662159564106975342891686870103636177762111043064586,6302379014198724029837365624558172247346834987619338605353,6752763283526606125489784041087439588190330384294922140955758981588564927717696538125529740065667205569532731,51629088884306447090355293888440099774455000524969740757390141,3109815400085126236027799720766,3644650234838872595242509947773,3644650234838872560057064117119,422944692818431650387718136746739540958356801142226027985079554945,422944692818446618722112270521702053547492273133842589132201579394,159656362607251299669239452193440608882939406835027819858529784694406636727437872925168521,6302292200999905456696606189988788216980949001340673872815,1904773562742372600634897133541021130915129670922918897626771162179555210524808116,51628475886090100734811950549628922738136661276503709164950453,308310325320554326405731254,422944692892006404683719537213299772096990185384087363720026444728,232516304045719527008376365061504046644622513335339559312998722059728472429498,422944692818431650386781456445745683622824236902838569880695788475,422941277927872234714717269890255366614976847176545910599862637502,304672625551501635699561407,51628990831541923248561754595797015658352916145358310663443393,25962603469058981067419515236668354,32174923050122514125766,51628377803389272498878402666771966179975394579515515476038599,297423793991242603572089800,28383000844207672591828354883791972894797611723256010411098424008906822601,422939670720108760532045288854435492761597582238224599842491913163,85080734004695224972547160525899846607,1399409924938080167488070440100663796716497,20528215259565542326379581488681939,232516856225860608436794250384871141364206911654008483269980669924976662336477,3050424504739119251528302056415,6302292200999905456703253384692649244163800845532051461089,25560142364285884263278525025405602158326709045615537443508196428586321726869271663599,187012236982918391228905319478371570928790758409697954427373543045684666692682287579550705,20690216989249354899680421005218802,301058541308287835116983283,422945697007493946937975010279360730706352935313902057461176521717,454594036860887058217718774,51629113452139107315507815098187430881663499821017334323008503,310731423965038532850406392,51629088884306447090355299206406897011263358691137764784526329,28383297420079471565404247699214352769105950738970909109022230478570050556,3464769505988727536310094376911561025442696510849452341414431736910847]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 78745506513809000344321283546787204216420046408200462485519227121910819815570574093832059235448052469959633955583314743341966479559683355289424988086945733530639362607972685256250088322742185013768275763127650403726862690492101777461449078443535155386347620369579318160305969358573554776843931433469338860345638880980496547504158377641173405882512075254264194861628364583719050293834591472716175820463995927645730044814751397580050000803607626743951432439131600022435591922056783970825496661121869584117004989505228410291024602714122931780665957338040025009864110331951380839251534095190625471943972618486823816114293065591333527982236475057067098116741145611233121610252556579635523784015655972445732613706865867111693389151330251416414170704815957203141505739137710399416839126852546173984412282405915382989098060436420867537617448402411924238619326479959636946239509594439205289635335013631003058708587603986821801838940799710038407346328046591813657964332271662404839904955572681111526810536845614536017742082606950521726824453230344989599466416634042156336530743672843404408890544591140037285814529071925336025205196909539970426697373700163081085299526087113916081167914134397694391797803032939716801098582077745829663308259551884628000618761537039806364720894667027821443007081235745501968403076960391187796976339700747624949110370976353842526501688355663854790174074709697859156389012863215591972978875074771439285695908767419618623151929415615957278745934219553499803966861368604053462577282422984956687994128712480095256631071196485484047481726253588210985841457509054949718294404507079732434913411581500834849915884446330571496333624885388179683765949090158508723988331661354547828210772030747584857850697906146609893364250453304794740035956874193131193541069959559488036989528362029315877370523455109764410765229192328889107181602828775457845758047676645158037358206341101706954238013758859946700071530464256785549905626811144228506619075992551259979749447929348642324492079334916004164764792841060559833375664356411000852914488041347171091826195714773017927905593844435406010559346868672170860506643773366253556312841187641035555733754871945429068482683169016996636728512339058627200303229806438982449748541888069323377088148424755062635513382388307415815981786925566547686666524272880423952644480047143940340232119039741274522784408787490100373781089947171727361431609857187829781386547519487499610415213696445746283012209556036735849172878690760926637680329795791122942800065144323497301133425947415026974385778316974054189692805956962267652774636534941143912419129152367396655142575508440670271805401026769955573991678147256126548707029098248637748655188787961955909357950491722340026434372488859112610454917628946951240157509231812688770054230756658787909392639918969522895980010879701106981817182939408560765498605212286858796267080351562033277838261817051205925510365916243152839479581732213783059730849246108788180981183200532862729802402783743816759280907569286924317442178942048232105891742646298751589870283986782201)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [28383405273031582893505175794665356901549942227921611148531616342732461073,3464769505988555801025623045348878175671742048062330957942593728467996,422945697007493946937975010279360730627110258606036427435718497412,2416734624242149627904492622983,212697087977147413617145313459472192650,2545511825121595661113846453387,51628377710591225501258597908388262070261601723542841093543052,28383405301005964425528955249869801432444340226232215689051593739365962899,422939670205166313558280635604379213928936332761107552881095922836,264782796915679820830594198,25561328105135856203069499519299148723704472155013931037895347411120302392696260973732,232516303830015269494941525295493806924964054258160916789643230362154031830182,28383000821169001802229394698009623066140074171683314613720307272363463849,20284826335856732030056890752554256,422945897874749479311759491148878523377861419696544002290249291115,422944692671216285434562070259297663735741612188980185911807366534,28383000808003358233964009056132346356538365276741860828235879853845304797,3525934928721257509079558018526,2287990063768978781201242543583,51628377710591225501258599237940786312356215637175256856057312,310731423892980938812478945,310731423965038532850406882,422942684243974002754101303392203866419805210736483333128430999011,310731423965091309408540132,310731128745075759459653093,299847992139194518105282022,51628745605305293131251022948988847794299237948237613202593255,15603882787571118977178470839301809600687959201454678532597933500006467753241165616616,3464772798403741232165785526451539989549312371679314225976086339966441,28383000827751019859862743110118402179419418307217309234992987040750949866,310731423965038532850406891,310731128745075759459653100,1399409924938080157815483147394946203964909,28383405301006968859919256443273114977081059395408142204020756780487202286,51628377710591225501258599237940786312356215637175256856057327,305894244352561382026794480,124241377586530459852765211717935005794574197904882,190000305306461627547900015420291687275789479139929185956866220977079019721979524941534719]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 32698663328491725014996447324879551266430608291741712151183910993765088091233114119793642109026242478935814315763943255578927402501470814184440139170879193262035551649946249246809294335495378365773325978180592066095255786141301863775325509230390542720467416133899871350423520770233463240156046983382086224428740814033699260723090040430553879055782826703220057633871696601091780762244399025873732176832995783839909320464387400936871420925791535598177245488599322577071002885004517531293206933396903988363256294554565922183602616277804208326035640057785594432462365518273529588620607346247002168564879058414918901081025351539817778801895625980589090610974189450867853027503745614884200982201813688456542319896706016291860341250785636749230164494195939146485197320979622488172122901993180290456183574181427986523991273387901842114199526413867960842857108469838009204568674758549815488349448065572836518590071673878231085559470853306129389133534942745385596762713697509682257603662784506334894535398117170275418688813565517271025214866164663072954290292347775417344724475729784481877986902779297042786707651068644478285780458326319632706821263504017069243521830015067438488488745482641768535932555295365279211019817064193052845927693583077388935743782412515818460104317566719523302721222264631023616939038103788171347196147230767855756649722544936549621412095576312188083277827145375067918321952643223993994789269352550576726968321331787112172462108935369184535443554146151588104532444292758348859258789214576505763231543432248768961832808419446453423134289514987523360306248242425521157470417170756903770674406023066351624949014791200994015701956650997303872974450011650497152356804127818821468903376017043585446772264279826930969753651888803477792109786640978941062569984991400039886409384759792843192789944465466772267959092658247324279471743613378899185571446269056089503886115115375706475971350058690002803885737793733547435925735206154522065162632237965559776198791270286941799339562313120318270293499467591689202100934152015757702230240628370723799296221086949406921470685096523591934174612536736977800133843719088847257480720912243466471477313627484912464393544073597014565062275277706802005038054958026837344695318174981671996795559040840383530014961787370647443354002340238379380561254771723065421570220449542986307065129242437897951436610547121885675950945515543086412983821802152773485501454132299246888724568232573843142470801309079195520465043199609224434769860289533735053013978414582339842869504532286981869966918247049395853069173880783231177808652666994037640203340713098618719322367662597606346904201570901703942256020948578983165606098088295673662539283402768899428009361065411420924572404513501029919801039586910363303897002552932009726196311030342763141677628656195342245290399580884773030033688207603905451186329673424043841816573037338793188996734510673277031700085828529166205854050662783924643562579342423859765167104741847662834865172039067722155613547482133)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [26043812393671330495384355800766205,422942684145885308672624655389740213242573214142011263259136415544,6302292201000039277508662794634414185977621292907748054906,232513542619163510652633189130254025427295671162670778024255663142457293330308,232516635032899184138754098631090552081174523592229396040513531117455207749526,51628377710591225501258597906197652836314439473137599151789978,422944692867486476029820713989169158416302167009642241042076850087,36750094003724708796328,3464757985848931864621103643419780355236850528445457207700983053735849,1047147903898251313704635677423001609508140475836103302010475062100339594403500437983176316842,51629064364377793236133560155049964260418533120704160870619051,2079954714274128687559286910703878406133678,212697087977111145399835008012397762480,2379065194834043080646387520334729684456687948434765800731968096698272196728903602,28383297420076056822078156642507621930325946016276288336301164661654345651,310731423460564987855558580,575683852395045860388647319866023184641439994441483608142642990821786563615508976124887736580986473732095]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 370873778634506655962488872276541444648603182013755392587804735503762629451958769745925874731495354531896076442390463500548900472739382533683475348347084149181130722045154677095117556763252235216721150097306337313797605802144804858630338939497814559559382316494458255849614861879403873721785208046217196587973681931632063734979793188693112720600058535839271550035984364276831898960445002199584089772481078216192640289644147144950832941285953294014077912609071951457620704420045754506361669006881611474611142242932332840812310096050475694124890264284554817600132923375446470429603105407593540633130323854641639966506273509967230137332641130609545644173654963440549256356279094893396401355730383637282409680654615514376962513029708140658241413876823277700852013053316728371629619673281753687830748038039585891550204179437295524715473020670030548346457204076679873841693071591692918289745704344882500735400396609545268913795687069615501307188373581049245178131904675488337116309939052020711501389297769095810548342819284420889163231529303524422747722262829468768904692402668705617723155583537266292498255457731957241326747418245501655532911545156470046073981009037680809067970904289843484357949254702607162474150223394219505215131346443249988975167200583357595850119345857353054350009723309562979480035823641437945340081221902406325506981255898952158264310690768675588192616465080076838305349553952631619888779860101913939218695772497221025938389206623749344823715488188233160157228632101766724380418705361593292138801705103159148401119335832553362626335616517338170031867350251191447438697087769626035083205750432541162115863451269430939364549206565585815304325718222135239425707420827169784521456110026154790857440970935614821426440929238472409085904595814674336061013620176248369097753255383843719033000665358540939713480493260383405047380465101954084932677984852103225939879662645216008870573789496286503584077197338461685873703624309198628801447126269613507355872728795428095410220742145327251466844708178342149881012634271863711861679753187500506929181113120342568728496532291759942066778811223347936371494044992580680423224953126517729389542385740108724163788054056042166545691378022704426394372332971439130992170407110721868336963577622367324532908024225275543287608371566926708601119967922945704516059245521081580124395987132780706192860170217581922253973470111202865296476287297691162917065890366306101048649124993415826800836778546290195497034767759349988911340844703144648431072923660293963392156903283858635092846453992775535787508362153498172430566873904058712649306986910919589320129460160666418875654115205203635526757807170025768628869488909843700483665379742508462650000283909264304197111936009172391720036285411299469008600163832948790753806721775053319200828242350112488983514963820836105731394039194040022259786033542268358221136025)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [6302382007352917595773562942137729087875215706262025984141,51629137999004331044691172496108873381833031567277190137436532,6302385000508270871242805640772810118821937188979266738577,422945496140310261254466230180075772221705715450561369946897439123,6302292200999905456696606189602492895989420948192945428894,51628966284663177819246625220677927749725033608515413064210883,769322778442371271569409935263889048735128746724350405,422944491803960752695268353807791393625510280940714626900510562765,3464772800211546531955322397097465220526687822699673031762158342298068,232516856279793663998865959675884808037466914556260815767709282073279206447578,217312980160701786098431799906887411374174017410337890403458065523255151868328577362492553598819336415489751232602124192104339967]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 5379561218196616225525625777972091157163677502916730256680438996677312475134249136655306517462151827843116308747066592786979068489019880156643167893091287133899116109655404748366575522166973499062405066085271281398017913951353500502662246810421224399498322768170439954606387345345298361474141199795952594922878503733697865908762645845478822301282210082299963169585323997407304617281707875783585898665268763290208890514000791047074107526390578477615662049955199769173413473859704761436680845138572498141946721873434673334540713410666815586544442873165693490956835181360025132620402764972095342828907187161585717382907517261298933197409618532589307118752940300024550357713437623533672845940524795214620429765834044163291748696785850207191173158402174826546685945117234868314507049862620311196741222221527535517493163701729625016211617930179255724968062819895160514750322801341655756635904427255980078563736256924368144800559595659961112196087202028475350964235486242414032070535679132291986812152905032807552560015049767445996536184243682336695409294096415711798973411660508230948714143341975461196682029313330264707703719602001554774123962948449559306758369689127195810158957155437578685486596223913734743470744845267448820269379177765144259242845510318751250942986653591554464958817696847451625501236509658614225506669195654959347180956971862718676735923296145149433283924068026184862589010644633014010848979115390720140133216419022514401179733006680087163581590420759019761315613284251472220432935419465950945800433650380616242097534968420056306423737947718450625680394163707053518190566081781201045807517945895689900279719551991420034441167066562516495296607357515538754266568701168153494417941063237608353785649137839588047435911869054320501882975450893895484223068013810684435044166152736142592106588963687313907896489395466963461736592753595754914136468757074725289890073089311894851035772902453725427952194386749680792655047801030129729941606045222114885412415368005336462785455349289358096100433987118756231056857198707126029596635651698718588916237362674019970760915336205260282630313404037720885344979761949909621263453304436429272508436526265291802773318846177595558498588944857915765814796097498528145605943961955961326596519566280880106937756091202390268435355452963409442150400034932551050686988546091637162275368155853367647462227123443000215485375344539831836091269527698321620104517532325498810869808070136228366597251352048134635065896252023587286142425739885651714884961234445785127071972886854692303058425610392292485408133070566971277592337791390832540214787189098345087945612838119225312414580971035542322574351938069960986397880397607383044403537790790972157370212302761615015240296562178070784422729938986861290644457237304873005071579335950562348635181868738562269007889133565771809896258507507103027491679221673931915453)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [93911471977828524361500236237086249806188333947827]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 436 s37 23040 (Replay.Compact.unpack 436 23040 12407872934767267852280129443204217169643478154703060683610908743714944045779756613990361385196096129997471371390492801047211721729943520118556446118119134225234238408021688137876086862763271744114197313220776700303963134151922774141819280252604936323916685518084238752450230326091458814862813582955977615028774309166449128578248255636873547139275141370844407178733468901162554511932181920390660725909292663570866547851830457385148488475545197000253455961390013510366061529595156996603479234823516057734004504620204546275788974629792168634727533352465716050301051580303111040951275761227442855661647295052476537134358932951866101683228993487839045801355738306545771706416015756848509006603776815059864385521110833937624995551789182568464333218772044958053194771281190093704140751565992104016318387596900527278662219053234808608667928084721388716871576956511244941289535594398590967252509112202043994080301755903546240399336049153457014034630770958042630893421700122873846591417629102403526921131974349171702684211146848913891692848797046874924277478996092503897923973976108371654020253421537748934544961189123059326277969880718555969400170520511243662675884348388202103784882639928842625281781538496429521924665491868436591682823579635748833632550246711675297245460722820016106683863637077115668857173102567647351849253387496916661958877519640239174291428646273703869566543379416763565056685045478804993032862961399360928040488483652282407735144283849288582510668758133828093149659727771202259331497599016394725654653940746998505415250466954661720223161598683649205515209723789165659531039178759864643724920408013892262598881895253911577982903184997478017189264096441412971908076558861183771355111614667460563476513908449382027873949018172298470641006220970357624041969935203109600710337246460881973292967627182260501674557615220112319593281092070738458990768404119067977220694566140031273012594413774634175769798839094768330037179172936392876836034671522728569383808124848048761754912301120177382519878635765441510698447894743820844490948078910632934005483192638135025846737009780283863127577671806504620273568198238723334219554242186857617887330042034842313587458682676017725471426700434220275944667860286342292420948502436254917459850424986869568680225776186702556673285868414671478301762136377337468174108293189315588770343958334032804957626394526817862340778721374067276930013)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520583504755677486722876100488638373422684497919991569448960 := by
  have h := step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))) 23475
  rw [show get s38 23475 = 231584178501592337520583504755677486722876100488638373422684497919991569448960 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have bit11 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520583504755677486722876100488638373422684497919991569448960 : Nat).testBit i → i=29 ∨ i=44 ∨ i=53 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=180 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520583504755677486722876100488638373422684497919991569448960 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520583504755677486722876100488638373422684497919991569448960 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520583504755677486722876100488638373422684497919991569448960 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=53 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=180 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
