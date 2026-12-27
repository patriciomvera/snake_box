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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 92918464454789) (leaf 92919001325701)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42333143932933))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 88520417992841) (leaf 97317584773263)))) (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 1204243) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 98416291111043))))) (.fork (.fork (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 46730922074131)) (.fork (leaf 46731190509587) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 99516071190675))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 117110136283269))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (.fork (leaf 1237015) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (.fork (leaf 88520954912905) (leaf 6789122479188201341064)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 51129237069845)))) (.fork (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)) (.fork (leaf 122606218076311) (leaf 122608365592727)))) (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749213) (.fork (leaf 53328528793629) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 35736342732825)))) (.fork (.fork (leaf 53328528777241) (.fork (leaf 35736342732817) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 8265006124671624773784) (.fork (leaf 8265006124671490523280) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 96218610196643) (leaf 100616656707747)))) (.fork (.fork (leaf 127004935774371) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129205167038635))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695749628042) (leaf 103915728511147))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 130303739125925) (leaf 130304812884139)))) (.fork (.fork (leaf 130304812916909) (.fork (leaf 130304812884109) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 26941189349391)) (.fork (leaf 61026184060971) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943849737030778894) (leaf 97318524510375))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 97318524526761))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 1466419) (leaf 63225878437923)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))))) (.fork (.fork (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 103915996995733))) (.fork (.fork (leaf 103916265447573) (leaf 103915996881045)) (.fork (leaf 134702859460757) (leaf 134702322458773)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107957927) (.fork (leaf 105015642742935) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 33539064422427) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 103916399583387))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 68723570860061)) (.fork (leaf 68723839311901) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 139100906021045) (.fork (leaf 139100906021037) (leaf 139100905971885))) (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216607263) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 44535120453701) (leaf 57730333745223))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 110514274869385) (leaf 128107668906183)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698537163))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921925) (leaf 44535388921869))) (.fork (.fork (leaf 42336231399437) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 62128917192781))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 8043744303020015894674)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)) (.fork (leaf 117112149942421) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 119311441748167) (leaf 122610110881991)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882073))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187708924056))))) (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725718605853)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 53332690051153) (leaf 53332690018385))))) (.fork (.fork (.fork (leaf 70925010329689) (.fork (leaf 53332690018337) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 63229100073059) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076771388835266596)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 1925227) (leaf 109412288176133265261609002))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 68727060930661) (leaf 68727060930637)) (.fork (leaf 132507057873125) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 141303419363565)) (.fork (leaf 141303419347177) (leaf 141303419347121)))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576181)))) (.fork (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956185305))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229371)) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985919)) (.fork (leaf 141304358953151) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002361) (leaf 141304359002353))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 141304224751857) (leaf 9482770506747171700960))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))) (.fork (.fork (leaf 9482761497348356702400) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3260687) (leaf 3211543))) (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3162411) (leaf 3359023)))) (.fork (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3178809))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))) (.fork (.fork (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729)))) (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3473749)) (.fork (leaf 3539285) (leaf 3244383)))) (.fork (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3457387) (.fork (leaf 3285391) (leaf 3375473))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 102264245534736))))) (.fork (.fork (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 138548129792016)) (.fork (leaf 86871619387416) (leaf 94568200896536)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 138548666662936) (leaf 139648178307096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886)))) (.fork (.fork (leaf 138549069316126) (.fork (leaf 95669054717996) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 125355869110316) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12482895930) (leaf 13893058618))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 14227767375)))) (.fork (.fork (leaf 14228774996) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (leaf 16644694136))))) (.fork (.fork (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 138552693194836)))) (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 138555109113976) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.upC 22 0 [23, 20, 6] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 9, 57] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 26 1 [27, 24, 18] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 0 [29, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 63] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 6 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 20 0 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81367350284301,151736094461966,327691245096976,433244361363473,362878838411282,433247582588947,332092513292309,340888606314518,464034445496344,393666775060505,367281180872730,376077273894939,499223113076764,499224186818589,19596021790,23354118175,27649085472,55572729890,57720213539,62015180836,53959954469,57720410150,62015377447,62015639592,57718050857,62013018154,178140481753132,230921334984749,459649822396462,477242008440879,512430675628081,477242006474802,512426378563635,398961164933269543421546549,55572860982,58794086455,63089053752,55033827385,58794151994,63089119291,63089512508,63086891069,34536232497912903700543,178141555494976,178141553659969,169343313154114,459650896138307,486040249208900,521224621297733,486039175204934,521223547293767,486039173369928,521223545458761,21745864779,25503961165,29798928463,21206896721,56109797459,64162861143,55570829401,32174977212080062009434,208931102888027,477245766996060,490440443531357,543217001664606,477245765029983,472846644777056,490439904563297,490441517404258,486042931925091,490440980271204,34536448719079703908453,512434432610406,525628574109799,543222907768936,525628572143721,525630184984682,521231599505515,525629647851628,552019000922221,525629646016622,516831405510767,552017925083248,31947657329,33021399154,31409672307,31408623732,33021464693,31946543222,31945494647,33020285048,33019236473,26576785530,22281818235,66311590012,67385331837,65774129278,65773604991,65772556416,67385397377,66311000194,66310475907,66309427332,67384742021,67384217734,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,274909317206159,274909316681872,257312835670161,556419732115602,547622564827283,547622564302996,547622563254421,556418657849494,556418656276631,538822175264920,538817880297625,279308438048922,266113760596123,279307900653724,279307900129437,560817778692254,547623101763743,547623101239456,547623100190881,560817239724196,543220758712485,543216463745190,279309511921831,274910926442664,279308972953769,270508584964266,270504289996971,560818852565164,556420267085997,560818314645678,560818313597103,552013630640305,379611858025047785011482803,25962752060549764298613802255945909,3723878398533908715133967536311,2525699939344351588941450088639,25962752021863400147132925538177216,27451673835331179581635,295005647204103767823323334,218841991844292096164040907,311907879299243541086212301,23909610725211147210958,2416152784,4026765522,6174249171,36780085461,38390698199,40538181849,44833149147,3490025693,4026896607,7248122081,11543089379,37853958373,38390829287,41612054761,45907022059,129756063437036,402469848453357,411265941475566,398071264547055,398071264022768,411266478346481,402469311058162,402469310533875,411265404080372,411265403556085,31289353326164871090422,33650536567599693697271,394124871286943072905269496,33945864629959086248185,191337842970874,200133935993083,186939257491708,472847183614205,235322603573502,508035851194623,516831944216832,503637265715457,25962752060549764190503219527389443,2525699939344351588937154498820,25962752060549764262585005237047558,110874169608,26714110299565811962122,37635807919851809476876,379619974628471217820340494,257527913381994995692802320,2079965361398734984301899256082,3179184782133857213496648732949,111947911447,110876397848,20203726429766389912307142815322398,295012141304800008190693663,461828554846805744978694433,473913975381508598435877154,2476177510334555939557612818723,2297839181240535331792960917796,295012731600610359648588070,2139382855178826834701491671335,2476177510334592010144664064296,116241895721,116243075370,3733781910583041524623104545068,301056917940763964056211758,461828554846805749273661744,20852832866560408377498278493196593,278084965896596592349352243,19797493857452180284986300823703864,31288614639056880046394,102286266683,113023684924,297423793991242605182685502,28042366043830084112704,229723062631056051436032321,301057360662582140735721797,26123706470962144219466,102284431691,3773395991840173693419877044556,110337495373,102285480271,3819501137640591697,696981373615926277934134157719443315626324,295004909280271238586569046,301050571450086497807700311,308304126367774272855937368,2525627403204806843238224007513,113022505306,27747218134252147839324,3783299521305122794240196153693,67797605706495997883648211980384342372,27009186215327559356773,3723877189608053071708579172711,461828407236833154376339816,3763492480381354750471275680105,111948763500,301056475002715806500065647,37192671763905632932209,111950074226,37634727005355653271925,114095001974,284125610047548079492993400,3723878399419406515654096589177,101211345274,308304126367774272855413115,2079960525695456527984223687036,302259054529800367040696703,2436495720376259463441191571840,2466273982050450724810612576641,308303240906033336071000450,308303093296051949375623555,37634654943360616010116,295011697718145550341771653,3179184781838709303914417492358,696981374102783336584288512231770889916807,2495908377567178661045159596425,37192671561568915329419,37488324078818037895568,3733781915305984538622387294609,3109780340941191454815375233427,28558900509164714133691707377095060,1742383307444945351012292010467320556065182,308312391481982579375968671,2050233034920795848607724900769,2357267557714295065874019062178,250271259014801328384217512,3773395991840173693417729036713,70456386216624323759461067773664432557,3729382946543309231,3729382946277003697,111946928562,115170382266,94768239035,2436495720376259463445487063484,297423351269384840449135038,461828554846790351815905728,3367340786149004507199608328641,24177890131257704209623073411109315,30992789678531565930422283925426628,3783298311641415349487571767749,30992789678531565930457468298039751,30830520495764186554687255288385993,250273620774712451441103313,301058541254246842370396628,297423793991242607867564502,101210690007,70457359891139638563532955323616924122,250275687007998150288773595,110873776604,115168023005,696982703574227489305465605738508566008286,308312981777792938081489375,461828407164757958756635108,302259497341767518455140837,3783299521304960605267365433831,2416735828444972180940004954600,295005647204108173386584553,114097164778,4209150892753042071183292895723,115168154092,3119720129029576518541408604654,4594210436187886066,2545513032866859723422497837556,195868859424670205243167221,227305210955793596409876982,3723877189608053071699988222455,27585315141253940271372237661835769,276871759909884336914338299,30830530399284500837703066202313212,3723878398533908688737902825982,116242878975]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3718725944834730161330944836160840657925263318779626681314977288038285807591599756008768167329169839692575943672355824331132713064966243589895966443129383285434822629282875249715308273240772389556860537146349570487100434910192482003090926838535267601065574073560100760867325481418249509957557533827502537182147227181429912144575648928260802670203856359459888582481711056419190450005188346941400233384057014750056833655343323030384305737759075102617304427812978374366889004950091952713501857319627149666975372172599012059467818418863587481574372282107682143942005742327785404820070251259048057846885356911925228496718577092264516312000489871251243493023757499044337062710659028543017633707138903121535063414818043912278841526633404320158656237227058867612244643647036371661398602437519485901260555385148080719230645085149492727724092862125479794020338462649049822607591380749565739548111203824268359738933818292182583069954155814251074782147795066878796861140676387775905224851498893145809099264489255700739767028506166492941294433800799690764221315259288287400912483770217038105138510810609356976349535354824537895591362983762139747026514493401849118615451954982662804297570228348573643989310741792324054942009795210328804990967501246403535265444076045917685133268885446066009163296244066475821119572256432341004834406415571132342439633301364160551998681854654308233508999204195606860830659824782415529797575879110989317153899386110893273147645721099621896499989392718483657832641374767293607118275436749377386954736936870953119742698199961948417522273866472056816266081820380954124292368170162294871477482804041925273966096169601935685475763407753230040401463478568700284431879024271186155225471094090231095701760850482481896105366899975424828080378693554721937143142643085209139012448569408327377542672980169098081800063082982876271777255937188477245062191142921757289124852093146245395961299327476325533318909321098661476813896286602591166847427119593793963950977843353428438015867237802816497760731126023064538592477185163902745266691002155717185843448052127178971567879373959777500909771604607201993842541865983444046134174752426151206468890285084297967997737534771000935928232945552696748882760769421924904530721442190434946510523208355866449206904216779271163546076757287256528297879250817675384574364953923922982080782609259321839576926344611871038643698302925289226243073821655663124558217547813518817089996996444133399056424559075199522692703249544523245392247739783737645057802136384535150795032642032284762343095872551978263689880012043350590010506993051784054958607412929322939963909577056774822530427112375931354116088629331999941389883867557993872787218138903331551021407626262617655729249487558000115756143430834344862649888821302400532257063272672260648804257715849803816367711155878072640678419260910972058681998140539307397304557488320413738239841055481714120776794833863946569052107878198137003837019629147411366596446318909997594083676583857915938638867549791068528378544686113523917405953907212937886157892107169342220260295771760777202344945674174159360040917503326908504751266288726982973145395528250677198283787403046672219261523114341078204998978753904515133473215202649751101461276399615463577779525588384619080405142722719009285762181509569587873138075101392006190862707015004666993443749665697751996045038922290844285088781955729731894526429358759820199797586654871825788288258985221474781174548965034943180800330055419863226633412674256540864110282000413272739263754329407071529782015807698304733691748406596820933773099442848908003164797763735993368025981421613059981546700072856782297292389990519693849861035706174804267743771593708766828606034020092012993675606103645587745460378629025419595856064819670221024194950638983213914615898211409456164208577906550490131061365643314299284194513652713572177127124614151234234880072224497317741188763508971018687870855505288143600687619768936400103400001442456465185762348354167242945539227076849425438013512243936896857316494892676191016485021556772473449137968518219816371505819683182306842430621130262209389640719004124657392804666414112778789913533500157145424850479750175183120107671041432291815106072209784834)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3763492480676610742045980365312,28558900509164714133691705498046978,102283252227,28558900509164714133691707108659716,23041728506161468258095874416710154,3367345621852282965716307153419,25962752021863695313052498836361740,301050571432061101766021645,102821302798,696982703330828645146361929322973008728594,2050237874164552062214156587544,36749283285420354081313,3783299521305122770042350047790,301049685988345562901713475,250273177998602546657006167,227993175263266558081669548981753938421346424538864270216231829231644649099942,3763492480381408725488492253863,2466271570988042082564615312040,31289353326164871647913,32027223089113253712554,20447135107313498927356006354031290,50624654526935443783867936109214080930040769618567715126940369,2337511298759113074572677255895,526608265955448500555082762844006765287706117664050210295771992830,3464767858876643596776032765551421061980360971548901758949167368934189,3464767858876643596776032943962828498297761344757437328116141635048308,25962752089563983969367094224262008,3464767858876643596776032765551421061980360971548900966269449436697489,289508606471590406023272251782135166874514704781427969024918804002385855157161,75640872632268685310966337959946017822079909270443,1047161832348874870150372795391524618813363411735446433237982432423389115912834681515180725247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1388575044375921104679448142079680644773510441063466167448293684729486944132800378963284618244232590009116722764281513659729057215537808525813898735314154856904977035373268179962902340247915034620073543037866485013461749672453163121309428406633358991612593963719313749196368181045030293963976258636892474886251642508198955016019015438132741711800537821166623826864305427744008475623987836672249693017851717390094503085387640237970977060180539971281131328277207940684405564100237518316904509365874949405630993817641335468889200922577100904388801492226733206518035854040189683514028323603647863347729729388400337687420076229960632645073103920901013311846366267421973162721873727611413357649789377074296784592257733531286079395261487691073533094868086345172121478317876891590695493065265348527969942036073128811623481478862387729965026510827751504057365209013542133802122239956160152486784234582926524520987651435145494723253374539245178390455338540691030150829822951430587463381798805847795729120578747980533771914397783999360475980994871174926027373278316912468909900036905332331569223010244125039069184888225543180838040278253458766601053246275203463775813961266724115841573035562693095269159093096956932597859476929039496463535796805539011085737745830784851071145588611918700217333604716989872601482052694485996407464613317441991080201643480516782457707671730218264588290920439413870424157176144471849016797784000146007282701653640712582911078655119300525431010880283545521523285402083710192917895382693847190930870318521486052624593382871062150942200603910018248407036429907522376073091103560402467864759582711102782670331243940125890047541978427268076522975716564558739010447881649036804156921772501976062656612689785487030407244093435942133433189701651335946982535096262666202297491730734902325048050851471438848986472875805705380981844812429611237725883526073890990521734420913648654798825669813251908868219681725028299663186929635818604972547439905349741055426904625681137195897574717337391185756331973526199852480750000852797783660550389041839428942507147951094486227028888842183493099016901591866041268615293926506830777392852869433154129960512884027476630575418492351560713717685866777973390290207782479957054945383219751168800453128582404525103851748856703451186634906150272620330236346446525519254817852534835546058088079860305082353185829376876132004082322954703482420246708738091552895771903309330954353530362770348673281414721321136189622451707704523689629070902915879323532780874671751791333112150768698045504830275735788125942858641805109554508655357375342593156082127310250958139479675223849531261970429782130541044623383509997300905232498298182063735829375989780457341736892366165222090094564743190753903882546196813566476650701920221561779262983711774660007947404756144489606922685538932222276053099954758818031493738174536791058309139856335475569329834065961504154049632408634327200303798)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480381300654490599134274,3763492480381300654491941311555,30506011840789780536712618435155047,3179170269858320935179512321297,3763492480381408776077034001682,36749337333016075900181,67798417171261757632956485501488141594,305885979580639835958940956,305885979562621034839184669,113020540190,86176994591,110873253152,86177191201,295005647186089369313842466,302259497341767517918795043,2476107384224474260752938898724,305885979634683029876970790,241814238730091270764696871,305892030166741407243736361,461828554846790343225611562,30506011840789780320504639868671275,2416716485041508486718147040556,249922448552422044946299815446302037296,37339633152170875229490,2773151323824055724554484061491,305885979562621037255628085,116241765688,295005647150034184015811901,3179184781248341394178352878910,36749283289818937464130,305895129976429694563030340,3819512132756870469,34831632655246777521479,232515751825123716239034859844292380554631585734292712582671271893802207319371,696981373615926283982748220930853237167437,2466271563903663596975080740174,696981374102783355927101626065837685216610,83086648750900355681845256572353123684,301057360662648111433389416,3723878399124258614864468776300,454574999821002989960435055,379620269776376397172643184,304682956502802060767794546,3783299521304906568672933287283,26043881735241000870702729293337978,304674690433802035743036795,696982703574108634964908876707067675547004,116241962365,114096772478,23909826915584906827136,37487134778853996598660,33649779844097590302086,36601258895891119216008,20284846164662158320711406885868939,23909718829193849738637,34684040540910610683279,33059484033738884519313,23041728536384761322409794609124759,4540129834176255385,23909772878986988361114,32321614270791040505244,3783299521305050712447506159005,2436525943521749829172438078878,2436488466673677744489534002591,37191554706249824998817,3793203037191682791817545258404,3773395996563116707419159270821,32026394321216353146279,37486702611429177890217,459410703171527897864082859,25962752021863695313052498836493740,270826834600862953365214637,422944692818431650386781456446410297620716697939208195310774818222,422945697399953502337621731371671072288865269227439509502623126960,422945697399953502337353948198735152981039954518956905355604301233,422945697375418606445231820688216276610263160126652782995494049202,422942885233841153212249622254554679575708746271413663108032271795,51629137993018020695022939909071355287093405249152504938010036,51628524925955447460551418253898615591070371688081445161440693,51628377803391831108025523137878514274239722848230375018108342,422944692892006404683719537213299853226628603090686781408970446263,51629113404246429143503634912669962202009153706832477878654392,422940876193436009812777300728901386523659372730046198343296521657,51628794672112692414787884727458670057195119546168360106366396,422944692818431650387718136746739622087995218848825445674023556542,3763492480381408751883483223488,188758245818256041771140290495912908226,32174472690159508329923,32174472685761461818820,27451601799733551109573,34535655966782998517190,34535439789602838222279,31583672463447323907528,29517529023204852635081,36750039967126250624458,31436639013189729228235,336094070185619924984600012,336094070185633119124133325,3464762926983458044621898055640453333500104404486564495268389892036047,308303831273901293110203856,253902021312832249476519377,295005647186089374683272658,151133585431458815287268819,308303240906033340366493140,279289906697023172663088597,3763491271455481050856539723222,35049271596843900279592537636476375,493256788495342665231177176,493257378863210619048629721,4209143638755366494641562392027,115168220636,116242486749,104431195614,475112864947218479671547360,475123491568991181428037090,107651503587,484794898125908214825686501,109799249382,51628623005671524557481645679271542027979684804596196097037799,51628623005671524557481645679271542027978504212975478685734376,51628623005671524557481645679271542027976438177639223215953385,51628623005671524557481645679271542036442313115851189996393962,51628623005671524557481645679271542027973485833850117717071339,51628623005671524557481645679271542027977618769259940627256812,51628623005671524557481645679271542027977913917165119980082669,51628623005671524557481645679271561850736496599623363430618606,51628623005671524557481645679271542027973485833850117716940271,51628623005671524557481645679271542027976733325544402568779248,422941679662461129174889641404592878070148623964159684992671061489,422941679662461132098428182953154081951307703481230748091740493298,422941679662461129174889657739476286178448688325816545689140631027,422944492049255832994324576855564467514663254509178274796075390452,422945295518277962489462347836610638095964516200970976551198692853,51628623005671524557481645679271571754256810882665562623612406,30255578934535570724343,34682797512225863112184,4863953572553266683,6302292200999905462144448185458038429171855177495247492606,422939670205163319671908921631620077098652003910476434812315801087]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1027169744152118881573850404689520908501003802061986620956576325006008455813530249286140250160080906818799954497017197777595109347311127388134018999929870172219755378057509651081611219732522405258297255321151565534973646120247579031294740715842655777803250713974452963363865082142051269156092608897454507911285878780806785033038546071574394814485120612941535109562536921374329638143238007797729594634783123637572645971394095841323800982622010211791210867633940518826313612419652833956003164082197830919505883713275234163865217213219031177058951162638462823194861587668967907637972108940433333873965136352186242070175274138334766731964335985329684574081712989216880625122696939318574059121165624471659278062815098400165610230645987305606782740941945972721689262023988959085535798058632538319578952076384685374401517506422001648007579387336521422421890544100146837191141589872164878037334242483290618263425737244778273320602529614743392570034820173690701292588589340480766210696243116249109908518645442716256819165212273751116492711053657294526871312132234418606130693527277879234817455508340907037002801282636779547671659800307688212144954146311884480997514308167166674856368608863070866268037515839341054879586301802441485991160453245925585412626865949027666090683813647477211545250323814523287927010255840369113050653791060672271528008140020595252655879095996748872425864033923210061113554431134456592931677396200603377019329668980434294489005202974787001067117777934074144417633226153560132170122498168295490299585252433844579768457017014855044030314033528842874809823966635949230349657847989173716227120816554341262646469396712253070589554304569616830944059047380428994315314592404953501129624987408907022603782993526238415528005439809338578926994058815996477733446229274049623183662108775437028394639044682066453288861382235822854156734569251963173230066823505090634725150884912267461965136650127780198257982115634905127055990917466189993336979999243194556956892534991628464330140278287922425556172542729413258694695324888419286350383570481373699681585717691555862484553969296141399524157748287481692512060751162081310248546180814321559739281578960605300424671781824303369371947405737950899239578316826564332478042628657200706416854636869115345640778357119111649826232996967866171645716895244497527478474610480213258984174183295775570301126332803030008017082434715520592392630106381455357976531742364340135617827865536335666138852528489434542198120450609300709143371419357473662310087244006104753522008814223119134345521821569527153666516186713364007166038115239835086705987361915956764298743035600628079983310124227737147014916058016260032091911938758504409037220380565583631623804615121525535365457530396056931050871868370000119455189946958437913912012337841155984326477859665840717766197565146867424832349634599639047432961901840938503284772055746048594866528415746297604408395599757050293024611465842857313308494602802272442598776887273853497096199612289190455190496332168415789533172207559860363213780586053466412984750243617785243128454662732768638741370643990315963704208466245481232328637309030527674150152620208949181669409732933889185719604043370278214410547462105055742520423258257584630279688296776884829032872866737733598033954327320246877739956865780490362968966514116604472644262748268301191328483374120577155388638487137480918954507853693054465833382306939216036121780)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6302292200999905462144448185438216881433453717546765030913,2416677798529620899475105158659,422940876193385118498486967715075414505503617947173866368461084164,232515972546182391204278989620030816161387790699682260971385652724589373855237,422939670205163319671908921635608734671371031097381906990647645717,51628524925955447460551418253898615604371802330799338964293146,249922448552422044946299815446302201372,285340734711818994744170013,422939670695588831878235668611099001504130512798297626480204486175,308303093296032159240263203,2525695107773648276458404779658,4576066273292424854,1312287004127529658985087727291440072627864,34240472021809630516890,422941679662419220615216170311427675428927857388576408251292096155,20447046011897116604632826269275805,308312981777792936201655966,30831778316589461103425851427264163,270825064199759061132023461,2525699944067294602927847085734,167502525477800362327216208234809530037,25962752021863400147115333083207350,302267467019820483630143160,2416739461273719753907621893819,27156778182317086840509,268409573888093161519683263,5709682305021128525822782831440113041165555395,154209028139565681923057529752102639313,35569592490168375711443,2525624985795799388758018594561,162184639830051325739460439622682810118,51628377710591225545876430499855299338233018582066810198071053,308312391481982578569746325,2436525944407211570107343935441,3733781919438559667073521162194,264782796933714012697237460,308303831273901288814614485,20852704107498876407818934840203222,34978161647371867461591,1904778991159204128963453336051661451775322390603557347123253113905369565897856991,2436488466673677744489534298080,422944492147350515578224921345979687119001849474458123589766780902,282914765478284221047969767,51628990846509527337891768077544184571571429341290109327284223]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 167493684246417359870575304033881880084025079641090419119559173934286042170646632402559706292404821105081608325170837619066892839254109441680247160687161177032305138696807659951119356127490397549680998620732455921687849670452014619622018362410976158205665232594957587404429292856536829726749137075421078103490374139020177305271672521754451810797847529215519794264799381802916301784456173707450880004573738183466167914572284012143583023429833041566932534921813922906307630112849427448950481772755212666596086645414819509051424416165033092619215991916533260551863316669593650890576570570385812447004189511829906263197236862091728511634056135134987797311452483193974636430109056881158621945288890866348985733833201597857324786017167389823307931146065219908245909669284069878236552567357042765653058536606753785602519334153835880816168992443847923713182473999716682006224605016334571435996880206778091781278332304497208191371934773407553283144502189022830428423943396124036135823411587978241117472025257944248612107718947160622236275448750710761770890458226995717240259025704155685741821183828069410714911608999061202080635044009692285314633817442910289957973463686047208510019861528454683748448807674236480384225503202454956148899989961906928698633342305963661446417216964323020825479435494810142265979512599162997511985465152295553321121430148879373523354786198664248847469320968869977970495302459424944813149973006658084088743084965841150546729287466410039338363866232947579649124278613804229887619667677525525445327664773591973647472404470865160904143976241443305718496662575013214277760207259063433532586599182724163782104311620682026069533532254156426617993262428106590659386402665281954597634169136196298706937019764624783318160692709039653892870793559451980474960405677989282027549908670939626720788569021568643247015841163272930943329086789350487790551645232068608038563565457224201651452355282419822632677282573130524529359795939174458369712130307396676479393538824576608224431200571402756960614403896206082309199905936788389303445388105018554028519956085969084024027545046676677908458684787240477319795336323859449264814120484119399700191120260383411203093956032569863194069345459709586446764546871937229343701650546368373244815456600949394555768809749485024625527507847742134495546691430361729441594481295014650609747716470451216069723196102333009635081841926846029853621198109736969437295184197277076764947744464509645613643982560509245064247580564544898510814287704851884265581304989520748347945396863935038731269919317129522824558468870606891349836652411702698329610484871469452982335724185814786188022937761116655949496074201390137210863015537494845061558537804869791777791041148541991846975454164113172469049710413939984969638879900843567216436322882189125043813923929512420962619881641783149431759633562775787785467838422212022314937790023146072990840799990156994796358663505550457520193688517590852528620094817860620206493836636768611854699823108596331407242281155757802275561321663899362182066189564583911199885833937634204)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [411048357058066173695498244,1904773562521516717537599092331133398861363051188759996438407075355223310115706943,166173297343346817027320409715485775947,696981374102783355927101626065837685741770,3763492480676610673863373527243,3723878398533656513547049146572,36306615475246240864462,27585225980556892053241344731945167,3109858921414632362678089488592,3464767862292122634476839524712062933687545317677430105521349949561042,51628598500710840167999258153114608668007825850539321213229269,2297837972314715717163786213592,51628377803391830126743732411492820520896193201619367936039129,45677323562231731524274072920384882694458347559130,696982703249649489134168797521465664575709,28383000850790494290114355363326097902157453030763974239467446979726842099,3464721778320796000455761637298551116360276497685088481546969346382070,36455018197933184129272,232514868293736730234502687084427362037718491165794452976525465530142131394810,6302361055265801680875159716375490961509873532194979223804,27451889966313866500350,34831632655242214119680,2436495720228595419067758450947,232514205618219670661232729030659990444155444504660021834033837162108522764548,696982703574217583366856150860193460918537,286547741313379242513242383,628608254103506612568437919512816461300472569293975172124856490260,3109856503562993133419739552021,28042438110221288937751,210378477368560881979758872,232516414406249688850386736904096773240188637117360739233841522309164516153628,168822178809387606603971444087015479582,232514868293736730234502687092100647058016316552752533149343547624991239346463,37192905966481298561313,33101942368427631102561061720889634,4288335526114975498044570999075,259947093583189105867266341,2297859734160186512993977932070,2357324384901914691888170342696,123626479682905264308842688850356738346,2297896001934774965064701188395,34481304692310739782954165007096109,301058541308287839143500079,229723062631075845329590577,34093618750726335109427,2436487257009826217531498338613,3793161928547610526922280999223,4143813095423580472,461828407020607583086942521,301057360770741099560048954,3464762924171193771733828209920337725601972832736235043351929585310016,696981372966780223431342817348940668377412,37634727000958949562694,3423140386208717128,304682366206947704148236618,422944692891991436348344121647610954923931538752907673175587723595,23203690676168195185877944975694157,6302334118695569880105729503722057720377781930828955031886,696982703330798934589699265315005591984463,3763492480381408725489834432848,3723877189608053051911195859282,33059303711606328695126,84415795567505076860223833260879026520,270830820106540948193810778,83086161844304760256977487909752543583,19797493857452180447155474391046499,3109856504005751019983640271233,37634781048553328580994,996467079352968408353419303963014310435214,36749337333015270103439,1881890119409363142700246210961,1399397295243344391407364573005021997210009,51628377794402863904915704757648371645969657506141467355027954,3423138174298003955,22971573338215467929294323619593410566628951696947051654508055619420822015]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5522739471803334040591893048461153863018477915653951756722022882804231667322282368434359559309741940872111725648967783650911757055909961048417423515434622460085372922616892251000278178462378921278339223640719735805846116520075383639801790041692972772495893544938730605744974828126806031909106027593471731725416756668589704805913303431000111720715371354921193947672567629831266573619204978996932495406700981521272642886791534998551380190157423027938971778514565962142772325336329178720104183273423606130668103618554314601333237618879037370273261717834842316295103318321899969311994670327168245533612375651911633484110793675732153734117928011285783467912067863889307890846074338840973533408747918759918688056481789231364509043369019141058046634527867388298101183863457566582443735736293571974616451916697151808308124936501742094593739361174596247218272586333074887727285161178566893180629621992011575859043955854051808273604873530443223483181015343702583919152811507986296586775834901752521569745149060052544350161850694514189565489112634305906335378568137277456509496721227966992737843002619204363049181573974741647789074083613322127660762608668142892690833357608616587535809872128589674125949846064024947407070909090834861986504849030129690113749575664989320714746185436332680845194237293589795930775890253529742247352482479999808999107401909664308575070628531349450614254557466079910773599634948441581744817076671078255410377240818519368421044208066166875503950127472289608521752034144198803623621970883767616367154931063630604335991996847511167700831163844778705637011767128278949955543320360290652112998754590133619215481450209599021272579577900972024498877793238495703570914537713858380604229027797673641457536918227042950011795619178230837112963411361876403877422298737908418150076272625629875331085108070544794704789093277279777382050474760882693001732029004065692801444906487622939650921359765570718253618123677722231630904011277341822680762756786908931093237099957213137153750893638103492412300552012863671858737726626448783024211039025984954280392815290403925682814071359261897548676553711677763127565818866873599081537795240433974735743886236824235090396699158218313436233546567039054886259440095452698714519341452400427041842498067483586953695147002540340748819148529913760020241427106467963742797018414608603018307406681919442474116524772833043110192474146348042548821442144449192918242276677569192314292933721415005246166686662822200467395637890423248015347697943006468319054372140297515406171447632408688562931382157726451824682487768656845955681303697873399773277877569095560370844261117394192961465350628716472877720319683775159909194493766515105500368162684034511988212646244649362243166007726965572390782398148147379698470535205859964156731079569558462364693737291169794881715507875228871361292761429530340608065432058629984308783150934537479496427846883851262382230814849513129914428542279640297694082485338613900412133297861571732232508737817183075668582112336105210661497294196805888226298112660554943512908761332087228463698507624974334386485419857365789759819839388993087051817147370100367886281784669906932247561426)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422939670205163319671685876068010568177857024447715335419800230426,3763492480381156539303864474139,297423351251352848142473757,28383337896205996949264693000671875248075655361808031671510367983002098208,262368634679266714182949409,36306507388855183972899,28558890586300848794977315641629220,2476149696628070683185024571942,165504058530157735322805287855783811623,244588336937372382973137612716209871400,388084079850313365321620010,51628990831541923248561754595878145296770622744775999607446061,3464762924773918233758113141749957631144047768815455443352744631376434,35049241881443712377145271124761139,295005647204103770776640056,257528356446190115056556601,3723878398533872664338930375227,297422908529501671079778876,19959713518990767974763075358464574,28383270468362135791397790941382417967803699901984728260127646915641645631,33060384707474399074883,30831481242412103922122629107849796,27894846130026611874375,3763492480380742148762907875912,243021246520722781740603980,1822468997524277513190264511054,83086161844304760256959469112122808911,20447125209836485198282560304487007,37634654943364911503968,227305210955804590183979617,37192960029470452226659,51628770170142969698806495326569789354595028373829366842301031,270824768637645866464057960,37488323869908681136745,3927605124642085483,422943086052026892338860875953178877697173060294709598852775582318,51628377710591225545860092293458301507356611529611169630165618,36750039923142027221623,295004614078322860752018042,259946208121428378947197566,279289021235282238562310783,264782796915679820830972544,2951402603913293970901254085249,4209143639198070324804252408450,3783298311641415384663353432708,23041778053986333224013949181926022,20608176124192823071773857920719496,15091123008167146522075523541244553,422944692891991427213557464018882730971052453300176378709568035466,84415876746671973370733302711711668875,83085512698250258351621328679371315853,128617809089700860333219428829049656055407378111125,124232813523199499542396869181042300533244967459478,1842276036823921285408309910171,51629088884306447402603848264364724757728771899657180140182180,3464762923367724812463518493751497173222455011425167656646375239490216,304676758396687728357284521,224885586339236506185407146,2080014525801965732132583763304575209904811,461847149182795861154798253,28383337859998869689597342578428294666784142969873451421379515016538921646,10304702164991035156725125017770671,305894243703966059134753456,224881455133263923552754353,296213834703536110908840627,51629113449144123657910767596303871023852158971392735969188534,3464721783342599991402262158842320612343101603762864042541408993581753,2525695107773648283055474547386,51628377773450776432139881186894403198939838141461628361546428,680641838234351290371258073467804696746685,23041778062448813961316353404705470,276871169560024181851691711,18199259295180862886298241711057086235334220482,305885389230764286928853700,301050276284162520556804805,28383337879748340028152963172488147070585256310332023436880294688494361286,37634727007558166059720,25962752096817538851017276697385673,32322569069099636366026,3464721778320697914752277886038908084467302328072766730140740437842636,23319422911065019685582,308312981777786339131890383,1372180684819442497272825114518492808092368,422944692891991427213557464018882244193226801363364662492235995857,2069068336826390947311811094206119741922002,297422760703314519340653271,28383337896203586493140484256301099488276199224947344265912473644637788892,6302367047423763753538795618258891299090516263183095601937,85080896283817784868445319669868370707,769331914433481477216057747410033242891829788755794708,279289021235262444668558102,10304662544861459577661835069659927,276871759909884336914471707,301050276284162521898818332,6302292201000083878999724794525941128756944059259739806697,28383418766171966524705997322665391932544568252888250250739226256178322412,33057736388566185253869,2476107384224474260752938998766,28383418739834451963821286051505419439786554460848024542309234277441969151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 86734618110522505595564361369379721617012328106364378142221259875866206560524914116904596677404322233539745204683906488647453238591938316090615196090459560556024151574472404361203891212909577558467540221797413697682354859499620583707796954083252170084183857682730826755865963013671225956881236742835441936021674467948350611355366926671303202444884601272679611537856398298770471605219656427828070020810710162817067464607990750975850381756864071118072698671127318786366542314290060483784823788939176663449156107258033072658230260360213910953909599696081832063397714532211623003532139831810911193459053303911931842206483199747933538730227832473093052320713084904295167532008385216181567567975640591048104470527883944988877923602362429223019442164224341053986981928897089723106421692786563442413674984545107022569835313411870931097249021120179490752745575609678878217737815171386739755673701464165581052588238989124764074615193603040545969182437218416166645535034220732518678561866796767788624587372636081334683311323615354941814833563818056338925421540461856274738896039426853662044433077352736855179117027412915538280963988131428371748126697055632572885032530469230370622267122666948696977018001745195970898868652332780942679034659893041258494711508796864222881421852276131100636400054501578366990792489427601398689289204619138463681167860128525409478722317720134131922728265217733195529764975948782878173390739458883467813069887226345483581183914765154801308619100681511517202745475869927272418473275816069314928958033614540592137354299688319024206255978863874688812801588148195109474688473980010598627244153909143528789085063633569899666188178675106985999560057999794218681386370191619399322270812475183340780780068854436536313875915126364272299601818356644958529823780141467667597205378205292557277361340170650119280111427703559336347961371981472726144156524403035935125082769993885751004510785979461085174646357006415439058414474435421709193199843230744129354908162295276528972013796890832354464307517264978563339037496262660521863826170325032737865654305891623366449517040060400089016052163608761805924252023242004630509260404455076632365333251727873126207013840975998779710742613702336482944202853634680795490392990238875246771699833325131264279311931437644501599159956785323958453996287848164987583619777969870433449293742770743349815847714726229207467267206940135839489662907584243154051053496924288400100518598476641175787384285255952238007133640269749648348163947830973672485677450373826039266851471077728080162211699517475041309911926316335008261939277722970738721886646138212864159864593034855945269376352317788968727727256295125966173476631600020011673651355349155443036719421383053166443848053507967974761942851529536199156285225726972445228955674345467132954399850599396312089463403950793111213759741518193119859188094015107260556709239289226975349106938116408610334603061765968976351039173481015557085562178199356776356087443088590626225109548148684513669108150065720940719412015464909794575679318502242600586807326700167786142497361142441558800130345947718152891083168116478671185637758589938076845431848541185912495480992589710465064034351224521441701571068441085410907085611979912968047218717125370585587301707783917917528586522600609447390426359963780084988749192811598552528992600614860)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2466253429278373500602956258334,23203720390355915493850629102050346,4278471909355921905637561998431,422944692793911720271425597381774557278122040608299004277983976544,276871169560024183193869410,3464721779927856647351907823326540202021860379854003064062560284089443,28558900518836120726630940724337766,302259202175839142352952423,422939670205163319671864320147205515507913944360132042752340696171,788460422152857674933529616894821714157239328806350968440487115121451445031253130007425648323774031993968,253902021709162212166835313,224881454268557395223288947,3109815400085126236027799641206,3783299521305122741461758975098,295010370147117773816503421,37339579100177643248766,270822702007711306288635008,232513542888776141360622649708572415562374617337185125094979975873111701724291,3109849250008075445639591140484,2080014525801965701904715870424972638723207,3783299521305104727055732284553,168167138960651728249619930630592470155,232513542619161864746071571772197824820461496615093216960643128536414917106828,646734919404944565792448748833341033326279239572201757898491174029,659898955863514214129688502293799837772241076464678093954231475342,21371262565424155954110080793374707725842371664955247001964323160209541515244826991762,169105504099037245870205194881563485889680042473278915843147787633297502722554746321968276,24771548244253392273797420962705226881860016126540789871561634864814299626167010466965,2773165830933891100104580144278,1904750941136173995999818315957846042609280210303303014559700832127110848274635927,3723877189607782855722345995418,295005647258153567938288795,3367337155829698736953710189725,37634654943360616012958,227304768017763045266857119,308303093241988962637880480,2476177510334664025948669975713,308312980876996044913450146,25962752096824622490822376517246117,84415795567515961177601501204367514791,297423351251339651318586536,2416686261453242200233012403371,19878583880573357099700322149080241,10304583293723303614053386203897012,33059159596418252840118,422944693161710642406266124419743400732284732847125046166230572220,664292329748109851069134687919590429301949,2466271563903627561579649998015,5709682289068607466861098061079554309782969541,31732093114755835894982,411052931922660649335397575,4040782583748739252703300099273,28558900518836120564490359022722251,232514205618185114663794472639027479487051369924940418310383443205861376171213,26043881727983313431868122499685585,162184315222353895374032518914072779986,84415876746691316183847136778507492565,2129479336930903436314551295191,37339507038185021807832,6239019592998017307529205662090883102326182901307262385741373174121598248180044604270143402965175767432109286,513810151120622790387408112,27156904261108635737330,134469257745065513670484296838644696275390972828917,57423921912040571678829878820551097884056216816950739883166181087555819514964199163958330381536415975985863924987,232513542619161864746071571776583177307794337754689438699550075972993369185536,3763492480381300654490329718017,2416677798529620899475105619203,31436566948994058132744,696981374102753636903678039636835883293962,1792741509553738363145053379855,2297839180797813474023931682067,229721734285345357396647194,28383337859994450389287289350133421047015358833657454040191087850327809312,696981374102753636903678039636835883818274,1904773562742372592405164292169711924821186301065907561471620335937282798080924965,212792345033652725940264230,252580904543996712395385896879654739242,696981372966730681650517068007222308412715,28383337896201979138161648775163825595923083251323684399858999058439773487,37635645818847963880754,2218584418816050208647251270969,3763492480381408787072150281602,2297839181240535331790813044115,3464772798604902822624438188888172815146369277209715646853253524528552,422945898487843479917931668230188339015660261873646444124214042029,304685907621590061551492527,232516966532475813256719554474699868073595711582968591535247515393054265482744,3464772798604608487698159310894285251173087339042320285417484793585150,3464772798604608487697793801675035486512029660971691227680121161686527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 78004199134058603658206686505821657800368475558190644120468235756769292284010062075071332125128782775444387468880149200346886589266736417843419230099599698502629195190979330927477582604268235778639472092118976909727957278095446172906603389282118557961547169539094143239929416450079733317125468335265162626437200777222022913334483549766777597611994548913763783738804333596441404529298290010702073794611270429655092169269675758006021743623879634176485921973094369542832930073643618585879504201837319205120020707111856077897840376125926447328028907009291867114336316669447480976773026248325536281709624549247249460672660323948107831345996633814752653613357502941282605516787588311025448634502640894600589188198813587038881823431450266699454395617600884970129076117507774398115263225069229810214393624086436610049985845582642381577963380320642313752748452913701861660340081225628021140158744820440303823471586733271217561372288177019699403309824625683606062525082555235995329736668978868689223061246973496859890469907169813918159086721686447970689723700548806948465455557412658628146989241944599326816224178001395549671097700437903805511222576291692994532608888727697873819727685969332638747419641658128494286863384434384205839996652561987305880818650171401083547363791486288941621616716454087916837361457153143414258780971344580622259382736185505022698797144249011313556386897980479493465849267246065322211288063029511113079258906931284072290394224940611548681140730695786860572682894424577584359471380568839728204112330678158113202672963282157902209323451553891560520772946948426099809755921046358660395428785273614142118200468380880208010476076060903316545221637802322773048191754573041904381703485174701343683919814940346169258096642365840131846994528215643242486324082941904322967886151167494691259464068247674355215943773977885268816733257758501510547564731927127075400215213881409453757981087173698581196689642242416948076821427718495955383315406549271955630881291808330720840595652051373358732539728718873226385264517386371752693192991609499517154197464561162241648410317595289510586177478315144252530441126996373997576977776261604924768136191567373392995257243661109469762177437061946235548565598963441832384386213853052096516982379603038307660781499103751822043662287977429296479478596783554226387336529833591374691053348181107654909476914765916787989586842364786679016000928425266401665435628862576846979723448045607175757864562186821875831757623009470746663301663334216669110017377936188634529579106428726929642692558345830461464365344968621697310751201128968437302377972076396592290776350838225713019043154296361556178112657782588446440468246926989528456731627818653049856983749090473721289101276900510135873780906153301831181455490520128044383289017610863227948344144329761502801020325844624131076801337474280141466795392553677118395048900293079137676328947977728040856306798342879316848600093832327522723635480783891891117232326391703900207890253116470229189152212132827172518535802372624577530474171082626009124802286080927128842162548016343911891910483867532549530492492155580699690096123475717347769547336670181254560716703600225581100022699096350164060416159104744582201608446601876119677056071229305926959026791585473050963927437667319558200391403049409467674532)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51628770161163503639045427797288609009543992307537861910896134,270831410996936421761883659,36749301304219057397260,422944692965566190644300920623774124895513643653851992872442568207,1372140142472976650750921245769689892429344,299841054757941240663940642,10304672454430092307594128318242340,31436548934595548847654,232516856225858963534887750610727050541273362113676711007054170954040678981159,1904776276619625851679279002898918751799462179446080133731540292179723657944145451,19960307762851802840660115499064877,2456268906358843221427883908655,28383418779336404717786707849533895221999592268391324993155679829560827456,4107749086650342981,37487135018548069375559,36306507388855989280330,301050128710209930880228939,257528356446190115055902302,232516856091044418246779711378174987541717007520647036248617130901891529481825,302259054529800367040470626,297422760919513692418055784,696982703330828660862397584313145031958122,6302328130556559029369051220145287616165429306876016631403,51628377791409708730078872851618306500523963307340772972338796,31731696813386354171501,37339507038185021808238,37339525052583531093615,27747164064665387048560,461828407164722774384025201,259946060457416992473521778,295004613916182279050862195,51628990831541922267279963869492520870489801049836259401178740,3169280050826692272139925954165,10304672454427731124352693495111287,28383337869873906245542278562286084411055422354210293964134469061909061240,1372160081785507831076795105509058462752377,3023870635284837924047536738611477890718210163681794683835511213129160354842680954,253908023169185266345754480522927447675,83086648671663730686843616574586756732,83086648671663730686843616574586232445,16414704314583192586710905811185851363873005182,7009756092778390097513412941961803940924817651401932036969242567375333349073811925980071016291719011645988479,422944692965572178783311771360452733040364679713625385779793403521,422944692671279144620295899164131059432277988885442419875703070339,10142324030199653918879105344380549,92968636646837253980773771734399841760489089806486103148474034065829718135044812745832851650161876615,3763488853160777663870545043081,28383230020207781958376594379401762725040405434584902379799467049368854155,232515420325542148597793002045755846629949168360867325029394545871633555299990,2476177510334555939558418128595,232516966653797218763454748770432884426988254002547649370192251489336398094038,3179097725453571856390997417724,6302292200999905462145113124083426897688067555925848661777,2476107384224384177762053463901,6302292200999905462143783571470049488893355169550124883943,3109852884902137712962876284921,422944491803960753791528451622676222961203406289394223737897656314,3356895154081615880963687540731862472228815173016391411782849269637119]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9568759379272307130814323550137871115123676549170299027970760491108970756056695939625346647680723513027097806401744617469383438793913141762465759468008443169087176091258784177789706867020075426382337285132471407077801804311240458061647442611656426046302430497362169788822395914342173351384812476447455468594242903329745525529905142318488805458692385988105675152757403610455521959488343543711437968205507597650166731021264505277785673122601587871005688214567962277185618455722554126804071306374310260899208277285082513065796251376172943352158605859506179102500642634248833128053794614193829615456651404129312936837755195599492007643607932270175700354148570805920083831617780431130125868186127895169437536202953596739286962450080658273203024793894684371903395120568504229363648251063561613311058727071622256628059881533794450130521019225235684273058541960268639655449362026580368192943635228677303166217713034196699812439530558161984002440781946202940814389828153752383933818953801366410981951951522062649318753601162056297739577767166491181115205533311394178127978026902047789859494883525817163078048560521329192764701601940903235438647508386162822999305034457117891132286686740848227502202334514217068531300132928851818364731123873976849029026670298843756220924804485569003303293470802202065861222752865245290644064378705540761772625238368686444822997487026796993513426532178241979347779865680130751753250390256974054224130553832559986753339771867323444306966126888546983651484391587129729698643293586710176005662834106020964395930335708502284552969793519709501933738061465537327851119142384962918257598642776913994639739868779845037205087462733831697989385521959217113670402640941135723216652462753655296096238895741174933238017493403816797395430931747160156789657478282987936932733540154437330836173125739979958424566414141651767360272869260886481610023841407057859545226495986686440767018849614052406792872817221596090529393921586053597337736819336743285818291794366180179489974535601807704929037075134926306813237976383706302816236443240375148233319049941955147157203829093346885967539633841397390650339241021197594395216950059142159415671068327879583455376111838159803886002184077247636843831676377241934902959629491341977389620872054901003697435268858854863366838074863889432578200028910593112600862026226899835930093012925796694192191420796728361397792925826806905665197293076254417436528707700453881843462031097322663025043361848511060902973406407538681166564775323273722146464641538583049850422988712238873901540328001725964149017856897841143004828580762508260372143488946925816286406957015408313340423799668376158872986934254314725175217751670677735993893420470872319445302073406028378068403550710208370340609784481853128788469388735119170721570790122884324704646603644941587612676945460508546746550876168816728284295854883703737723980510412177672347117398793241374203140816380322199083559930087818215510547047475883425685219254655193510807562334408232367570210975617527385284573253388450462936029700089848585846945067257659186531384212708026268540273828927416899346814134225378745551660905784279723803976)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [31569134927394822088992608663798372545284147248676299673768469853804608157794576171535564628977254461463358679589757785415802,769322778442371272234348580501715025283398803852796107,249913362983719222503246424401524433102,422945697399953503433480176196912341633803579056169170097553711312,295005647204103772118819037,295005056854223827994550495,259947093583189105867464929,51628696565447985422812998669715312854558678900030761841107356,210378477620868030871773600,51628990840523216631384389724581802345737530329383053038625185,1742405908783489147590041849003479107805604,51628377710591225545860090299616307800968582160858315150500286,1822459324789465032247671529920,28383230020212201087038163910367946588261286231367755566004886205784564162,3464762925577558910365654439864478503405118495517538983561735175053767,3464771154908150816187229274695098644041451337034345519466693857812938,19797731541939723078021076520542667,3464771154908248916855760468701216138859368775526440910975426781684175,1372184007889431958353581446328524059353578,301050276302181319259103725,257528356446190116398080494,256321348637542010306765295,301049538378357579942175216,1047161832409672204977341151356782513437295800933015975861535998538307552153487111794033861119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 50182301016974504627279787442547632074719213366905478825971055899283243287605808100693143794468112229699457475150377345779492561484708040691321595440959768409893210849660961129556717756961868506868004710802533275335691216641232209217591382516938515644530814933107769995662342633483872792680342064658684005753575580878296414033216656361207643185263088856311054438820575229580684633926062145795033421114705408074065338965588333767026834250605985092416443306299980670244491178878902592002558243947544246979428062792566864934914724476847343797320671802587315959849120727657189761241613034166397597808785856688062695848447135665448988882520054700645601535295724121659822612554576513478336349874666161216917745671113912387488364066504121593703168692643462578703205374415490322245757254124878488778778847853432446805134169229096815812387370431962988403487767437818339338409322083449238647225734623199893479279540302227365574618788749443762441249018828488183262787760027001939730144588554434056395651985903350469515806912175702964764697317954388215299784588234058645006543106292423189809780539475334351602178969761404089579184744593273315399520302072205311858804096432670667849112367851066862752683891988585137280436490132344904114460471001019551919646342717514763497501143206226773135417497376855520922659901609038568725940860043918461794377103898044019188752909204039719053123309142375790173336766380110750460855942391063466963419739514183719285028315472319527651618748428028147633019896453922516991942135894714442071805835516706462133508986691572486331730903652664336852317307786182593824875726964921849203197491604237144596793099053941745093152078814476132824370291480409939252274945641937654573810063285081303079310345019579954385567345322464769661833186841578009019875145615249552780423090859112339593757257634589889645782458274092918119351253393388936970655551670518935458145871568362104317966314532306747965179775174118556561746105974807721104525397478530979122892553608070013563238360779117768182635573092406108133914305358466914785922173188776125084423419553386750244581766253607521585728858911075394055691744566009656832938849724528951501601615222348279643557294292040069159046816982112066246201177478884207801226987038483810319318667875582522797689380928900300078931599602096896289356320649782593468574892514630070852395512248519569845476977028572448098050792341556939155541070271196784912886253202315872144319244182838028213387216756097394654900132668924341003965460844734106418313126607614238319118176251938723273688334726070775711066199797288601367778213756294298695016502076443912440939549405926384176376957639903237911621372279150014296604387956781531848882106192760689250964325057688356646800033812060312162280298524693244222589098699211791773573369240045149937215325871848221356906940586544881203874146907109471491006369510065587184161312831878270989722476908019492139589567873250131683840732402226042829617822796996696434810539361856)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51629088884306447268783042854792404838648040874662496016704118,3464771154908248895901844691582033578251188956822097118770513608352376,15603934671473354266489475339250142445195864923608578852649878079363029928828577030823,769322778442371272234023962909220331722679691651228380,37634672962157171811038,23041778053987071111786897221493472,2822658050523853139839573467877,270826835195344703128052455,23319422840687685444329,379619974628471217819820778,3464772797399405032331802018406841421018276556934523503689383002677997,2047347418577496177410013833326671870894831,186110094013833078342154258689424597748,3179181154470504221527139689205,3179143669062061910571241382647,1047163324440134315856262988047484726506292297518362182532498956952717573646686209885734871800,19797890041791246993900453969011449,23285474029140240721545706242745085,2466271569954772120498770584325,121639047752758806251238961082931290888,14848516575010090123745772657058572,4103816290599479792122311665905450514641462032,51629137924171428083862616654748484501763343848964664345928467,7761595871243319678591300346493684128935191319,422943688335001482751284487902876565862523494943468598409070289692,422943688334938625027141499310404824959157298338747821768768922408,769333010381129283251449565107451662060147968033334132,27585225986601521151314490605478773,270824767484555028476109749,6302292208673190482438950340197063448997297541178467460036,6302382007352917595774227799653318822673437022858077185021,1047147903898251314609261374589535189625746176507410930198202790849411181027280741067166786559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 44502257978791460532948806069517601635197082122970066256706424726604446722384889954248621449478537834170283907459302235164092809858267198989157450710324363756683204615561671226246977839674314773050366039001447274138620359428806463015467940382562354427010449382889594762581070942851929369333937384242200208859882102634175960288994768626168934023836798970687165527114129736652482748378849062156947446732467934940337394758934540958649260903039565530670817295920319925278344372441392473003126537033020153588910463414117101559949915832068390061353660893749246927698910446952408580982867666190105394130333782469547244651453598453274580895689318978434603672760226733092008014626224216825078504264588478892024887654134031513022896764145115844787511148412004334916199968622818372848490612322508433097678638959084191881799796655648060481834376671776906145553129861829907441141664355691800142298331530759842035193573280470202463367620536358639651600614935486893431103002878182672135067606719516065825549683031640082367610944653578173591031926043441798534899517088356595572815385257389208569025942964698907817952736448057998526592879433667132539122769993644571316846451915809154912150185640586277962719736379795382287893675701954273779842574520470285101317507337159272433162568572935882503777316780478443674719485105419988144332903949221676725284419761245736073465419601626932344284536193666692947383661383959159034882200936821136477809780303804685496806075089892760485071570231224617683194902185925232758928004994678859981493735754778482517851687642699742879155448325453594601598423088177261135293130268075040214374368313170850347052978567414504931888869235665869172124769155809995531542155718681944804913684886353783277148373938148806656966817918340282825867715437904498275373369287945459182624034462998479918180651323499565037313127448941427750451057678966680713496320121736791072735631212382757714542389655962702043818396053464208944258856958900306193480395206431596389609761916811317787397342619762466985155090430803896098754847593516850167973005679737308585693034257948261102494445681504143807363016621612979616767123070785254686989838075957947041459774234404102846360623362731915522422627921079902378084598370911266257071256478503069028184082019420303433323678156612567644429496461005105633903774924807326678401163154836555110557247665405305714618927675370248348762384330440909116292144767847579723647085506847678494734765569819093001290949738129405952896656532362577108882668217093465048359554500648898076412437727609249578483563934103449890042538928200529830820666152767265246643245495549888741037572533244707257510809283298568978349149040936047151302332706019063289612791668618567190768227064173104801787925687111227785283874088941503545944824648096378174958647204799535641102260589740055239392627471337208443943955369562703751954498175179552756248097462276141223936305738147795845046836477296829)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [92816461081100220736602829895634927973297193428113,51629088884306447268783042854792464271859184769061982921729307,26043881735236867899202532417643806,93911471977828524442659600935017980297627009197343,696981373615817339209939120385329359103265,93912765595280592770651743933395570810801689109799,51628377710591225545860092293458232162162672272547324113429804,20689870358782732148458634468369710,37634745028553745442133,85080896155033330728815108903802217865,6302292200999905462141124060416794502652330541660567217634,19959703598541800994579548502992364,6302292200999905462141124060476225303028189479389119096305,20689900071763299397747418136290804,28383000808004563535585901765043559370940875598453705652456412518994388479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8811852552920426849199337437940866082817401731469667320256250875358599496947650786099768700806897504047646907844805687574005767013459689655165266206981490025626346932235825535161213111438407698243330542059581034815943812559995590831433512831893227819040583287602366530423433783244933454626207630728266805327344591971213976848754264581060578986651230639722092127373569043106272258593481839726637827218217182912976902770021077623084164519287440171286496789663802079881230089609011099397524109447200013387358635381267302672592708586831933817555859814789649803152255639108838044263052187882941586453402007013666669158745239667660074906289106977591766331016923083040810694588645288077680607146111977715249347416998724892992620123838583525074451520147525938324284883165332856281852799229545215816635804690259083280816389323216654914999896712985057614825253101455823791091172189230527366128894411916510579150745455960572058851701127679378222935501519114700696763216137909075500559563885985459503000839832308020298504655304036390359497207315964192438122552173532187171142790030525735150741681027328274591962271075718444584670092671893423484074241155443892419179546754690961423625162230896112025476054944357997799467804488808229864119994886547971281628238587439969586004767395963036974230136581612881229889819857169548016890464377980078390968042988717072762935920704264730136905559555035025137942777398359371011203648062162239935922479241979568069635373989935131719568497532418694386767791332802269744999262557281636936731668346000879454264066051010869316856849105524822145224138947528849578105472497874916694356793465059724132984758033889391526074686116649934758380235387710671466215873345869306490065206920501958767913673732455182800785071081248150499851216517250817478180541047043207547291466618126433827249823872960708809752492434703426224884836479054772777339964040781806977088748857106075453852903832319108379616000422639660077038676891085040409839273904972686955050496416629064296595704713084850274299998165771546289444308543586013423269377527814078427071530187524192799735027062133280469398673561411291682442386627933841180447327025296742808805387350771737793239251849956873538638124373052453230276365261654810855117088945535316908400779298661007141938435307438886336987047473035520120559294346560202250423976950206554812470956623803187978893982110326566602245913622714823453050777521218277672061693447382491350894947769412845932982040087213630608200480748257738122500030074280860424262938141814878671291113260722327611951280211764017503304971392159588879128275257680789291437524625901523474860004615403324152643378435247873967474103801711921018377464998760298095462751457812354055024880398356567139029043100585410076582905007243084191811826491263969454286472421044182156256039919587809336521447439452987265859048179120)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93911471977828524442629878284816935024737683154468,6302331125540216697201267030489884001483099197318229829450,769324606746714630559669864204266897305199832143406923,93911471977828524442629885538371852712512731391820,422942081396894364209899680475983204452733004495804166148641957709,6302331123711912315726664802814049996095833732933225457486,769322778442371272234673099051745051237859585908713295,769322778442371272234024022338811044702905367759071056,769324606746714630559669864204266897305199832143406929,769328991251626623268424554491763263697054910183810898,769322778442371272234673158488584595904581446778398547,6302331127732692264095446257992119500606130869674724730708,769333375756538619965025451791919501753095433604736853,93912765595280592770651743933395570810801689110358,93912765595280592770651743933395570810801689110360,769322778442371272234024022330345169764693400978630489,6302292200999905462146442027431856767030426061754358835034,769331914254901287732879252322170912566268717391849307,93912765595280592770651743933395570810801689110365,6302379014197564363864452759668810571801268296315824940894,93911471977828524442629885538371852712512731391840,295004909280271238582413203,25962752094399687247816815367071636,20446481443538913166225186149607321,6302292208307815073106224367128442541382793961030537881498,1257898209957242648199701637027,23042055367062242984571076682065828,4576211425201858471,33059411797997385590696,51628623005671524022214758923498291287428231502763051088521129,51628524925955447460551418253898615591072290149465110954813354,51628524925955447460551418253898615591070224114128855485032363,51628524925955447460551418253898615599536099052340822265472940,51628524925955447460551418253898615591072880445275469660465069,34683500108955326228398,34683752310534458976175,34093276356190658504624,30256281531265033840561,34093528557769791252402,32322316867520503621555,33797732176031713470388,6302367041576151354552264705847386936367614120422303246261,302267762221753456221333430,25962752021863399948954746429089719,3464731657776554193689290804834775303154908345774838470488964201359288,3464721783544031229238917416376338879398733170085451856954935613499322,232516966316723829483165071086011027845961435774213789508322266823480446986239]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 88497241640463467429605764716266268772568389266083014103420367008867966764603240671857495121952533946634204256959757825682319676776276080433241740768725019997914141131995352190395130389595425780429819427954080659716557749044208900630556100270476383657540215370969624012285260125266667564264795355147430413626511535833252148779159917318558191914417244947319790370541061572601565742915806082652196701443265801742984557079629419888226890085291471145308252092607879105463097193661885295114338814210188947293468187272625238508994243341758428064872396046500469659217970912987132875609295496486169361418864480975792787349189766707996557601823964853369855308389485986293344372949339844656702535809546392503844841641749001767193623160690078991406982797417644280912897170141761525627969821945232485989862421779204874307782524851820051048101207858785570161008534063142604327986503059058034082350349938483289421415532269987581865583807119843433690481207770480150064854370360521518023536742981088800193647477884965669842876501194590182819546802405806993002693324354259276462341572392805615220818215920130122736704722571323002111457666626480486036031169997917351073608336717172901386963001763676816902395959123019481650864103326104376830209706748165192169708597354868801175977368969711678526719993923866280266088584130595519191311102522926922388756465529700064246153453507347664231157047715733207775307895694843641325080826887450133028862675622488255167555575343704644853559660610268028266802448235346403506146861475636606787576370272552426071676107732300908876148893462483043021302320860710342729226656390384189888315785233750964384774304079319384827550413477425688349118519778330951454305275221934243374727631387020432190443998587348178979668040607730240087122885217250681907164836580366616638712057315702397438967475134068475033558491296586681446147568066088200794514403267839537040411555493825579556270866015936527217625534112681779487336765539797339202405864433903984499056171941739518782679804724851794651033527409014108364536460556572187851056662964140561305126508297649349667892657706737356369315666627661207755018057073421561858202539442590504953474153642753824676190761325358777161721748377605618934200167054812704032600404713509433682297417665755096116982802367293428892033003840501371695391751104761144786532643579720690005615018385418331662997485801388091372489586294106473933585493272903757936741289962732553777579406930876146239455172962937755474335144237723282450659080286511494676571139214528444217936298220490183188673704926494894607368528923290012705571379101425876043079815233711123929514078410813068534896390633055596025537359266727180641008011040738303281040408941124520883834792731280498515571109981829718824816017667090520238577617910113300589915509775339546824943466809989733222079308156065379917004490566645588402543904430346741202843497133498996033937016892653595174707502960146351523374891056464395429529341141894203587029642564098499018026986078037099978630059684111204950206055652531690819571653866643273090591817804588802886269539967448595988301965443200)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6302292200999905462141124547541288105732748080144937036027,6302292201000039277509327408632306643914163279425551902976,289508606094098492318895940588678467143423904038150113448986922780736957098246,64474454428924465145944010310200109320,6302310171625420832586843048571608348518954073527801522443,6302367049981213082237858582489837507007895255426645534989,6302322144247012275083208701082951907711607157452406958352,35130401220743132444074223239965066,6302292200999905462141124060723803632394924705850455763341,51628868255843895822206254461651847220367402198509054961035668,232516304045699780350939591496706681019913289988712511660062145829033074403737,769324241371305297833940313228650710437638068589472154,28383351376176920043940452935954421264357983698262010709128215186394491299,51628990822562457322605158257618444533778893412999322951133604,5709682307680071572560361366379660830070253989,85080734083962072817891212690069268905,2545511825121595661113846442414,3464734948785129349777215889694997902189047652057235843327787742964145,6302292208673190482438950096738823562386975348058395421106,3464741532411204035957743274405347012876195737773972322347868671093175,422939670205166313558325237094776194045591873318413312556966783417,6302379023333376872097891312027686700260304385440821979578,51628794669119536080257850672664225168897551123539017016977852,422944692671291120530176800896161942173737502909717615570471266766,1372167394162077348693837990037183735310802,127827371994325045215514970821872978599997364470874443102608419091432983554712508641880547,8578361954808408928338683745532498108403059198357652039033135881231274872032611202358685532465661,1219712913301750858202277474627866321660415]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 38867878420923272176821738558323977105039807534750700200275515841918735255394032271741274596786836124960298158729043491384895151023442401455800323267936432929664600856113903362031371553520858096576736586309086583519642060405461925916986083773078273944128035803068737093753378088326922710706292899101073046805052695270923208663504577322596183409355189998646440687006856566534945316897420963613659037691327981228979892697508609636328417088657368629788526775099374876207277277135637501278502451118158851068930162824882206797207957341172538234087520330093194257747483252160112074834540665648539426446582412649134597343143053232748861984371706785259326117602366283349872904353615084634879295006455902950325511511354925544403733535615913396296165845733222311656309196827254886734240856488953848164307470394318878456833938976572738126405590969791548497389174149924178048366089598236412117677555518295677728476838555184019509534295186733841816974496669452897039414857396764911393257061525002708709726918798989355895155328150281175256680693824611527030886578968587859152510946887337475408176316703387817279609862501613461673307541997052416249486693105714379212073020413858523080311377942317996417008992373699820326671860974383323356151561392182593608957478974284195948753528532279519213016765727368652321645940270392625029385699230919032606852739107470425131847203200739223296831022205665822440341654959776886240670528422990812567439141475238685082656661962659641036773910170461343419846670368007276592334016722855569750774282487530150303661189712784936071859795706184701882078630071288718186367851547583674168805538363846354278115438460729874344473024518754758845372606247400556167280456345813759378475590996983143941315472874663845479274700283124852644637080235278510721831282230437501392442806656497182475911218195656230935928715648884170350799684337075996999751821547796276336146628622506651970270644196115697559552053906330875923218955398873489353683301281464987197389242734190671459833612278077372847585784394454183965311047994927237535283511591507830673495287666773817491521160434104879007118487123107759745024320562853982066652012956710008233365576515558656507278730731505683310180280766184513841279733215500552108014985458326322139126417100153164450125614129116313846299324347802661806582065272157733492274782088278624071881877660792979875044778222548253037433110528449927375807074719994450808830445930298794259901970833310242780516853535674405594005736771910643512408841093669633933612845722415554000542872548061939465165115670956053962077063563730615042364004296383770354021075598281982489991132084957576569035178665753566381885811137121267270682020320256354111471508823622289542973840424105161699784771748753016509634768983549582573628293166717610583864946426731607825410171007446883990432077398841605650577562046353080474947767361339262018574034729835797729288113437289536790986287414840641736922359500082584637429608962234409872028499728038)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6302367041576151327328345150402918813267003909588514679552,6302385009644083379476244274231614100944805845096666672035,28383405301009580232335869386890132146170995192962309414771958062540303359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 17187098867824732444086572656461169990417612500608004261274279596330574429887508336411811273394592170072969216766753403707592961002448031686674610852016900021706584076024275596202592655628811257977414973540772955143601069519413491514382830614778183369692375932560384400559981780649176578443014555720670179307458516101950144364296317593426633287296814013386828617812928285815553309619298840556802623975362132176629995216211037275579644953717122126195689861822539244121814392943782738312998768100768267222439343236292033847221520041849229586222009931830364089487361023231955691906802890998932219025487170090278434467518545591408910882413595530298583821716874769917648056082891620081956950532511306164499149743970222828558092867728329422628704958935178003372500663105760561400500510705753949130117176724459131854231623503843301762344117907175282334120502713961459005620623625361645216176308602642184547021043885223784127715156233890752763939789087434683930479157557126002975464268984851208471384256325528322411771755851393341490588594268571290530414217381244438317912420746578063709438541688084197960193551742418374382060699503370714022247699142559554068746729366942833850243034327916359088987696256597616934069852927609005627661301249287965374222974306694269570928876551534543649133068548063828405020942920082897213504814082476041329688008986457005822838717893868922628886009301096605639115381612282796237195872012456446478863227615598424595618962703762285511319886720196587305247798016385984710183038522442579109676321745352198569765459762265130932511242585297568112567004771169455470433212973637716645872467116715481933294380797151196802886159839071087440841275640710975010563350871084040710617461984045637097224258786146275363061820837230639932096855055571369055966467250437006395419402693759950020856202700733811858063890468338880151914871719437236565022570175247024623123418234499123280785576979320651126380906505213983555584221512744483112426405626551068106768676844211498756833166421838268501639289403996217729951821297182417514530766522869098992186089728191159077121455921641030315913019219590683789201386858157612810413961193565625695269188047802714972945099536830019876602095293027616798659272214934876062899058851837087250026535361322379877287175592573578898577770782144647384864571008900750838570150102390388838943155379597800068840448395094305942829252281407523169314212991814415735321202751594675477001525873292716959149436672252256279307318306559547538905367519671674282262626610491079196709280381105499854782993659205330850101526077267845843534830215866388179751913763853694633905726384069028809914980436677063393573669066095632814002928204198077785177618244246270486590047630135992474808039243351431723193844755217009048103423199150985)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93911471977828524442629874651692931499778315824137]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 10 s14 11264 (Replay.Compact.unpack 10 11264 16866545417513529530473952241513552431349141976492543684)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520585037251218352611734458835665523731868112155514125680640 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11273
  rw [show get s15 11273 = 231584178501592337520585037251218352611734458835665523731868112155514125680640 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have bit10 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520585037251218352611734458835665523731868112155514125680640 : Nat).testBit i → i=29 ∨ i=44 ∨ i=52 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=181 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520585037251218352611734458835665523731868112155514125680640 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520585037251218352611734458835665523731868112155514125680640 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520585037251218352611734458835665523731868112155514125680640 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=52 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=181 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
