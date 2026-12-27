import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 112710479126669) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715))))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 47830836387863) (leaf 87421443301523)) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 31338296188949) (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 119307817394327)))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771)))))) (.fork (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 120407194820755) (.fork (leaf 8043618172539877081226) (leaf 1286173))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 15944730714125)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 103914654638235) (leaf 103914386186389)) (.fork (leaf 103914386186381) (.fork (leaf 103914654638229) (leaf 103914654638221)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103914386137229) (leaf 121508719730837)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 88521357598865) (leaf 88521223381137))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 55528894275619) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 125906229436579)) (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005338427555))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 97318121824421) (leaf 101716168335525)))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 97318121824393) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 128104984289445)) (.fork (leaf 128105521160357) (.fork (leaf 128105521160329) (leaf 6789194545579406164104)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 129204361715875))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (.fork (leaf 1417261) (leaf 26941055131685)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59926403964941) (leaf 26941055082509))) (.fork (.fork (leaf 59926672416805) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 131404458762415) (.fork (leaf 105015105872015) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 62126769446929)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320592)) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 31339638464533) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 103915996995733) (leaf 103916265447573)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 101717107957911) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 66524816023607))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 1548349) (leaf 35738222026805))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 33539064504365) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 103915996946589) (leaf 139100905971869))) (.fork (.fork (leaf 9298023808194401697964) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 34638576082975)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042086981)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 14430101703) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 5167996939) (.fork (leaf 6107521035) (leaf 7181262859)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 132505178579145)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530437) (leaf 121510330785989))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 53332690034719) (leaf 53332690001951))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))))) (.fork (.fork (.fork (leaf 9371954918370892693662) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 53332690018385))) (.fork (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 1876069))) (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 125909316706469) (leaf 130307766132901))) (.fork (.fork (leaf 128108474179749) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 61029808136231))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 59930564976683))))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 70926084202605))) (.fork (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419363505))) (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))) (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253)))))) (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 140204444672243)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440295513)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 141303956300009) (leaf 141303956299993)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768221) (leaf 141304224768189)))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))) (.fork (.fork (leaf 141304358985951) (leaf 141304358985919)) (.fork (leaf 141304358953151) (.fork (leaf 141304358887647) (leaf 141304358887615)))))) (.fork (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304358969585) (.fork (leaf 141304224751857) (leaf 9482770506747171700960)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3211529)) (.fork (leaf 3227913) (.fork (leaf 3326217) (leaf 3178765))))) (.fork (.fork (.fork (leaf 3244301) (leaf 3162383)) (.fork (leaf 3211535) (leaf 3375377))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3358995) (.fork (leaf 3178773) (leaf 3195157)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277077) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3391773) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3391779) (leaf 3309861)) (.fork (leaf 3309863) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3506477) (leaf 3522861)))))) (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3211577) (leaf 3359035)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973)))) (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667)))))) (.fork (.fork (.fork (.fork (leaf 3440973) (leaf 3457357)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3424599) (leaf 3359067))))) (.fork (.fork (.fork (leaf 3490139) (leaf 3318163)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539301) (leaf 3342697)) (.fork (leaf 3359083) (leaf 3457387))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3342703) (leaf 3375473)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))) (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3383707) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 9663807495)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492)))) (.fork (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 647179)) (.fork (leaf 1695755) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 105562780467216) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 95668115193886) (leaf 98966650126366)))) (.fork (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 105565196386356)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139650057355316) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [9, 15, 27] (by decide)),⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [27, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 24, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 4] (by decide)),⟨(m.upC 36 0 [44, 4] (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 45] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 6 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 7 0 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 16 1 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 27 1 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 37 2 (by decide)),(m.bitC 37 3 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 51 5 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81366276542480,151735020720145,46182978195474,81367350284307,151736094461972,81369497767957,327691245096982,362875617185815,433244361363480,362876690927641,362878838411290,433247582588955,433251877556252,50583172648991,59379265671200,464033908625442,464034445496355,464035519238180,85771840229413,94567933251622,367281180872743,376077273894952,499224186818601,19596021802,23354118187,27649085484,57720213550,62015180847,57720410160,62015639601,62013018162,178140481753140,230917039886389,160547220000822,195734815412279,230919187501112,230921334984761,230917037920314,477242008440891,512426380529724,442056560644157,512428528144447,512430675628096,477242006474817,512426378563650,20669894723,24427991108,28722958405,398961164933269543421546567,58794086472,63089053769,55033827402,63089512523,63086891084,34536232497912903700558,178141555494991,178141553659984,204529834561617,169343313154130,239718501879891,204529832726612,486039175204949,521223547293782,521227842523223,486039173369944,521223545458777,21745864795,25503961181,29798928479,21206896737,56109797475,59867893861,64162861159,55570829417,32174977212080062009450,477245766996075,490440443531372,543217001664621,477245765029998,490439906529391,472846644777072,490439904563313,543216462696562,208932176760947,204533591281780,490441517404277,486042931925110,490440980271223,490440978436216,244119770468473,244119231500410,525629111111803,543221297156220,512434432610429,525628574109822,543222907768959,525628572143744,239722258862209,244120305373314,525630184984707,521231601340548,552018464051333,521231599505542,525629646016647,31947657352,33021399177,31410196618,31409672331,31408623756,33021464717,31947067534,31946543247,31945494672,33020809361,33020285074,33019236499,26576785556,22281818261,66311590038,67385331863,65774129304,65773605017,65772556442,66311000219,66310475932,66309427357,67384742046,67384217759,67383169184,60941766817,60940718242,56645750947,302267762492004626020765860,274910391472293,266113224183974,266113223659687,266113222611112,274909317206185,274909316681898,274909315633323,257312835670188,257312834621613,257308539654318,556419732115631,547622564827312,547622564303025,547622563254450,556418657849523,556418657325236,556418656276661,538822176313526,538822175264951,538817880297656,266113761120441,266113760596154,560817778692283,547623101763772,547623101239485,547623100190910,560817241297087,560817240772800,560817239724225,543220758712514,543216463745219,274910928015556,274910927491269,274910926442694,270508584964295,270504289997000,560818852565193,556420268658890,556420268134603,560818315169996,560818314645709,218839483159155665702949072,379611858025047785011482834,3723878398533908715133967536340,275657520292919820109484245,295012731564574974149791959,2505885644570463920013420826841,25962752021863400147132925538177248,25962752021863252519119547878772961,164844231180928110042057451347925373161,275658258667057333818495211,295005647204103767823323374,3367337155829698736959615799540,311907879299243541086212342,23909610725211147210999,2416152825,4026765563,6174249212,10469216509,36780085503,38390698241,40538181891,44833149189,3490025735,4026896649,7248122123,11543089421,37853958415,38390829329,41612054803,45907022101,129756600832278,116561923903767,116561923379480,129756063437081,129756062912794,402469848453403,398071264547100,398071264022813,402469311058206,402469310533919,391704363136410020340699424,391706724319651455163306273,391706724463766643239162146,31289353326164871090467,33650536567599693697316,33650680682787769553189,394124871286943072905269542,33945864629959086248231,191337842970920,200133935993129,186939257491754,472847183614251,481643276636460,468448598135085,472846644646190,481642737668399,226526510551344,235322603573553,222127925072178,508035851194675,516831944216884,503637265715509,508035312226615,516831405248824,25962752060549764190503219527389498,25962752079892577304348280902127932,25962752060549764262585005237047614,25962752079897299832976133247766848,2357267556681259372349974155585,110874169668,86178107717,26714110299565811962183,37635807919851809476937,379619974628471217820340555,379620269776376397173166413,257527913381994995692802383,2079954478262363281442927645008,19797899952565706490440786109403475,111947714900,86177911126,3050432971794649084212494340439,3060334074553449714211733901659,20203726429766389912307142815322465,295012141304800008190693730,114094936419,29856974723800339790458176694391140,25070326037989090763931326180462951,473913975381508598435877224,2476177510334555939557612818793,494455678061052546466845035,115708039532,24339961177120204072243441976840558,23041778044314926414897535674814832,3723878398829110705291095970161,22068380863841420033864592079065465,295012731600610359648588155,117296390357397353511685126152612004619517305622908,2476177510334592010144664064381,113021456766,82956423551,116243075456,301056917940763964056211842,4100197654363700845708936614275,2416744296976998214624686018949,2416735832577565334771339530630,291385511383846930658562440,36750364204313750999434,295010370147117758516138380,278084965896596592349352334,19797493857452180284986300823703955,33650536567599694778772,20203726420095426365493659035701656,3060342529211794655077981491609,102286266779,113023685020,102284235165,2436495720376259463441191375262,297423793991242605182685599,308311653576219430940381601,28042366043830084112803,229723062631056051436032420,301057360662582140735721896,30550979072081988686251,102284431788,3773395991840173693419877044653,696981374102783336584288512231770890441134,15416443854579744614076152982016431,2466273990020326953745671557552,3119763651097492908273139454385,696979375635865440794415236090395668844978,83086161844304760700203810415336296885,478750269027835068952154550,484784271504135513069195704,102285480378,3819501137640591804,305886569966464981196739005,295004909280271238586569152,301050571450086497807700417,308304126367774272855937474,2525627403204806843238224007619,2198811231504886504404969624004,113022505413,27747218134252147839431,308303240906006947791933902,2466236504464184582819367490000,105505984977,8600633083084023788327799076557267,3644777174263631533926868586964,470277161668759962972721621,67797605706495997883648211980384342489,301058836672367999631790554,301055294375075096216506845,3119739471842978618173023195616,664302963572076130396118206641637491347937,299846663739403247293075938,2139382857244862184151906390499,680645826161727554313344698854611398824422,1881890119114936044387171766759,696981374102704108421036125896660724355561,27009186215327559356906,302266581756288517379789291,105505788396,111948763629,94768894446,301056475002715806500065776,2198841456864400492345567285745,3050424501049752422387882791410,111412810227,3773395998924588214412358717941,111950074358,102284038647,3773381483992414502928971338232,1355837163944578456514677199955956259295738,3525797111177821447951515521531,193449531919818659144962556,114095002109,295012731672674566863458814,2525695103050705262472007455231]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 214044029406451757037720225053314972936692623769128351641242848319244004569025978457976409772369417563510291332010422038752970063820436208140871639363886724337314849725886198229364027377092653722115472036139515375591658511716381955110658927260071176022354588463996114337900137042699209974396569062915933225718862577669435782829838256628478688675080282473215347895705119003405290837196752658997847777613272504123122799230867472026969268367033363750952545967797651795907167885115470925960817616822776529912861928058866455588203194074131606255368807492403719947671342533308412635146483857832628708779686286369807248559844693125968508821789503003698754732811765381632590037399992390206656083801457586229012228186336391905583508474399043049968864678095951223294806602035349795803508603147349964522495765751467721285638773064483999867800024322079303294891130837885514139046013627912866417035553898799266305418141140908861396591041852789904588529550716063322486968184088538303124069166415947572556508297092968288489691135225485873038970482490949414052577951721783678761496183105522307898582693338504773638475447974031776454565122003105246508788840028213038677174789318165575630120212920423208974442294293824260847432851440850465038889891714436487922456241733734241840590232766342310278123094888803530001464660772640946029938832561611775283972934579521500266104261682042820198662585623189357226783486979227413624891211872108405802008153883816899288033384423385842070076211909009727810433257938610035526135705111687824226442072978308341581412642559836965570884261404047086314867908018554161428958351650939432805499562902761557082277230531775601874493634497427982157134952931369901172558143034286437838171272728000498488075966750864135240099377130102187027023454362342197378275764826670476429806345569110838862101838046493275820393560911662243932405770234967383336126017711926088747709107464349165107753734220810265418712499106724604042532686180535121530875476698352307160700080325179109478915437019432323039237039172721591913211410674756057492936287512474015177046513100333207989321869176677820831828239734686124443175457659593859174828726734478592845126231720528686777314500890627061821045597379478140709879807185533885029924485186361371059158560700540185493538818087693669091320521029285379638048892704666492010586467403873067031239438557135252590247183580166165671965141119726739304516005356138914701352622846365551584530105795948898351394396701725868818058735975424631636090613768421179170831878780169960432942083893246536605324402863333136920413389377840336100250073322866479097965355415856603011458891746691326384217221815722701522090231686808520277212591346549837595443911487870305780296753078570944783403553816130294078272385963118505888215804959144420994138220393315309558534865583323565610038580945798994773249395229557839725362413707006705826603131534427978207939816179286978962768211703400414517606711717483419490262066727964868670451570767308723050515829094053786239556202655820550344628558857034025628618084412568032202561061034978542901444441753644854951676000946797927679960212260419047996686741779177747760216794805441031948757173557199630075394626160892485011888089227919293946875984645312915557502633676120784836253166568513722725571534461740648314698992494847720781999126886212561756100098539974202084076675590873128927245678859899526475265582707892951572218027956405864956308568507554173097248236735700268108602673652066961575944861118506080501092849996186973839605608651682905219886649095820270802358957427930199121735052305412070889124693749478215857260138603998974182242644260885897888136065088650112733071203820691060913352725236133892652499438676779217278304314532782893618775552590339366558815109830958050359868541279630070688624797403863687174774125453945885148713807206062076487236957536131101276532800727349356208281470091216121786307614576716676233993216526792548282586070208781672564337081694920646148773284621533279674266067293722982553898513719192913328940003158432888195396368526690219760230727514872905813452837801517574032584079972355141970506989622848528797029010983182406473561204533860575152027394478271305193808046637875588661297519008476926057006162513250205463693526365615887967677162877474580485223757375439580837528982563578067928665761405960606068204678974275586)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [308303240906033340366393856,3179178735880328632802003259907,2357267556681259363553881133572,1881880445346907620353327534597,46773449806549502104435078530350984275945695023626,2515715418195150098764623778317,2218609808767145331504047919631,165507466301828424719526007485348647442,1733320387077744279796490441236,297430878405763610013012501,3050428136091370625695795515926,2466237713242430244858865783319,2357267557714277038278685790746,3169281252668854067275066937883,2436495720376259463441191571996,2466273982050450724810612576797,308303240906033336071000606,37634654943360616010272,1733320387077744297390018794017,295011697718145550341771810,23762234693481031799335,696981374102783336584288512231770889916969,26043228021892487421968038046601776,2495908377567178661045159596594,37192671561568915329588,3763492480381408740881655829045,3050406367162458202950262493751,37193104116044647141948,25475914766626949163754738743677503,3179170265135377921183987667524,2981114373781908800883807228487,301058836456188620449813065,250274653576205597506572876,24989077542822864908519858592584269,3773395991840173693417729036878,70456386216624323759461067773664432722,111946928723,372358007887384040822149717,43204940494870398008804077117526118999,115170382427,94768239196,2050233037134693367833318298209,2436495720376259463445487063650,3367340786149004507199608328803,59818018515166774244110451217749119591,37635916008439206875755,116242420332,30506011840789780536677421177148014,479948568225676996370371184,301058541254246842370396787,297423793991242607867564665,479958604479581744309408380,70457359891139638563532955323616924287,110873776768,86177714817,696975387951878086046353748768250269405826,3060266366442401038075685769859,631607277945756658586032111525664624611972,16795033614405725789922482620338824,115168023177,3733781910583005487027845075594,116242682508,3773381483992360453135567295117,25475914766627096899847914417197710,1938453072505124126963317885607733932200591,30830530399284500837764636974944913,28558900509164714169720504127623826,308312981777792938081489555,301058836672297609680687766,24502240263406274219370601326875287,4248764971648702732978275488408,114097164953,37635771961429442106011,4594210436187886237,2047375332365407694500056957029573159162526,696981374102783355927101626065835537732255,2545513032866859723422497837729,227305210955793596409877154,276871759909884336914338468,276870283918123871910335141,3723878398533908688737902826151,116242879144,30830530399284500837764638585557673,28558900509164714133691705498047147,3773347633478683026015574561454,2436495720376259463445486867119,115169989296,28558900509164714133691707108659890,2416744296976998106867177788085,30506011840789780536692826153063094,85080734083956028483959120700346536632,77103986340849304360926141043612717755,3367345621852282965716307153596,295011403236850093464883901,301050571432061101766021856,25962752060549764298616000473764601,696979375635865440794415236090395400508210,93912720993800165649560400498667286822648196535092,422945295273027782809217418598189300600736033741508572827826426706,2060125676673734074760981287763,2466271570988042082564615312226,31289353326164871648099,32027223089113253712740,51629064439218370151075555157879311546259288204074048919344016,37192365281608807650193,3169340499331282296842927215506,19797682029174297879312342805287904,422945295273027782809574333979837463052256690391622028092320945148,3723878398829110705295390938109,4100212171066924124447533011967]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 42288363461295827061361582964334061767425951939235816490031281713285458301050224182711384140910777571395459727745189810963280187441621552249962330255397370005256555015420915073819943034606454506888717833027023059023562052235888148964638615864483329780610676287844998602492310481239047232412806909349689578052371978535003622133839835493067606078609880644191613422850500110721303290757315950810024310420705825494890312687405509093729287592287022047876364887037510357244905143471044656251078986256033554995905605012492801040622061686944615716267794823500913240195482386339881097783919721998870540186594618608913717408716696561344646381368628690758780564205410112596127464167271256064855629345952141387490902582954159134102110999040803111329825028054165647935800244605264401515903659289330978521564223284115119710620892939863625833579974383371625243396415101841046791337320636775118571605899052649585882693075805378057286200515761489477244268050963607407466653871729181088733495043986695654373246616975983030171802173885320176223347016099020355077988912107797984289878444699408838511878825867144456951499183644156924874226478622844704714161530775573191815999043639287380644838438371234991720194973299391077578699864272056152726851253109103840838914625616014154846352132205801609873530009063993079213039501263356112809815812900141819145490138660320971375165805890523210200325857841755989689174899699863245209353879288929365508153588977522579289660298809616278259283963572260041987135088202997733705712453668709570682919324150358587327792126661853164963187088902904630847525356345621278327285544018510716670632372119862555942839864752126894964195556369855058064462701815227952415290174222673668756302960950526950967242270627002778789801998317437841750579884820052313210769218785899966512549954658505766333496925516022102130454454432354098977880965226563848353442682072120722237418653970314098044130650406060495369371797113215147296579160429752192396491576434951138518336200125267499228216823620611076138903503699007373129941701115760679460247042659945493338333183274519019604479306729711244022758515770042699536014229988754507387539927308559623088916330224200998456979388511045584458947609346005001209391622312357875947116911893281828901072938486378952851442435852853655139256620270040005403967861029971075549370697394529060976153593717698834375173253888639551539971627022952085504427359879627645957171663625034059595087058431225169135119708121604633696387294960139163025289509847583313049930932018982883745259459709227298451381618697665708311761325363971788754386622452885485735989849066856249998437306587050794919971861016572353617940573022973194570064517966776520556373650329420807481687421486546230930893695269548703986481106181091348575167697312539919342021728311003231189953523728038687123643313234295331808297298856405431681930709452215787718559213090004084470342679154153169314817408859168944977710773553587794788795048638845815674063724724212709179621811647409397053339808983686026702706979232960604212033624898995264537890376155343908920609355108613537466284303595944521300158991726489891670894048496518537757138054080596500057514040437111726888609875301479288297241489662949636596763527934756010655501567561835500217796714717342718509828)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3109780340941191465814249509912,25962752021863695313034906650448921,3763492480381300654491941311568,30506011840789780536712618435155028,111947453563,162184964378319173067663356096038966427,3763492480381408776077034001565,36749337333016075900064,257527470516024240295744674,3050424501787622185336264856739,80427948944520380696730340090217370794,114094019755,113020540076,86176994477,3179136414621700494063458063534,110873253039,253900692985116129179112625,571742174032912832430850755511723606807732,241814238730091270764696757,251480184924657298249782454,2268127411667032521142139196599,2416716485041508486718147040445,1822468994867658184605565195454,372366714822651027402134764,372367305118461386107786477,2466199027616526871086307972335,295005647150034184015811824,5397335743342004957008384139956039195459458289,3464757989264803248125348478813665613047975470761076765512131390379252,305893801864919384413312246,34831632655246777521400,28383270486465297392460310039586472235672233035963103910596109495344469244,3050424501049698372594478257407,3773395996563080669823899800832,696981373615926283982748220930853237167361,111949288706,2466271563903663596975080740099,2416744296976998214634350712068,285340734711801393967174918,696981374102783355927101626065837685216520,680645824944624516937202231289189549872401,301057360662648111433389330,3723878399124258614864468776214,32470161148251430589720,99063207193,696973397761173752458366480077895551161627,454574999821002989960434973,3654553748068777187027413112095,379620269776376397172643104,1747775316915505365225059051482657567085863,37192743583977506772265,5709671402691565407028321741493552573827749165,114096772407,2436495720376259463439580763448,23909826915584906827066,28337117550869238256956,29856974733472189105270564448539967,33649779844097590302017,85080409535713575534448343484636206402,85080409535713575534610490663407588675,36601258895891119215941,23909718829193849738567,696981373615926245292694270235690526577992,383168100815253521239532163320635263188547134939370825,83086161844304760257265753474571834700,33059484033738884519246,288967363785980987213878608,285338963392004954627020118,16772098722737419833344466591986353492928370007,32321614270791040505177,51629113449147778839300789550110650036271276790556940695934300,232139437269527187454072157,3763492480381300700669818606942,256314707179050564649096543,2436525943521749829172438078816,696970071039894946381681397786508253992289,25962752079892577412450068075025762,2436488466673677744489534002531,37191554706249824998757,34240472037204135482727,32026394321216353146217,37486702611429177890155,470287197922664710911759725,3763492480381246595901639005550,459410703171527897864082800,304684728561435151883965809,33060384698677232178547,232516856239350457007547592429266297606617900182715969429851320428905423607159,51628990822562457322605158256644770026930260706493110964098424,6302382007354300410763902337476413936179151915163546195322,6302382007354300432541973820416475597835126790796711728507,51629113452142761515822965255330941427002992421751591391368572,51629113452142761515790276879728342898442253315883283374314877,51629113449147779107083962486354456622712664156666471562777982,51628770170146625147979690216620374953455533559103102435890559,6302367049981213082237858582370980752880270709251118634368,6302385008913332604372917469250205170566016241350206723457,6302310171625420832586843048452751594391329527352274621826,6302292212328104383303896867297955282388627016139062809987,51628794672114519737969237701563298143249055699156858765219204,51628990831543750571743107569982773382824558897764498266297733,3464762926983629708073565295182462045860905072070257165032122614191494,51628524925956544166598791591909795527777755187796578131154311,3464762923367724821442984553447218524191447765036042854084027948111240,6302343099623131398289536709776000430588198162372649981323,391706724409732243803739532,51628990822562457322719499114592120167659350860427909431465358,3763492480381408751883483223440,20203716526246517828588604154877329,32174472690159508329875,34535655966783267247508,27451890065298370401685,34535655962384952006038,31583672463447323907479,232141651671581512439567768,36750039967126250624409,31436639013189729228186,340930363327552033328272795,442485446296811935570007452,319167042423477278177629597,324003335781555780356019614,355439244482730615270086047,422944693235285405837634039995171552456837420859197394957999969697,285340291935918021595534754,305885389230775280165754275,406213243949297436000261540,372364058473490014717515173,297422908529495076428682662,308303240906033340366493095,279289906697023172663088552,2971186666981249111185874326953,3723878398533908715125376587178,3763492480381408787059264886187,3723878398533908730530352502188,3109856503562975099229216085421,493256788495342665231177134,493257378863210619048629679,4159609109565641063085958895024,4090253029095270880087980479922,4090301392622498481251604567476,4090301394983969988251246466486,4209126711137056274081923863992,4209143638755366494641562391994,115167761851,4248757717651027156438692468157,4129886453165805148516367046079,113023030720,4169524719433412293938318611906,104430278083,105504216516,475112864947218479671547334,475123491568991181428037064,106577565129,106579531210,489619974782594029768021452,109798790605,6302322144247012275083208700964095156683035615660084729294,6302322144247012275083208700964095155502443994942673425871,6302322144247012275083208700964095153436408658687203644880,6302322144247012275083208700964102410533101208614485792209,6302322144247012275083208700964095152403156684627830478290,6302322144247012275083208700964095154617000279404614948307,6302322144247012275083208700964095154912148184583967774164,6302322144247012275083208700983916704716584980787920016853,6302322144247012275083208700964095152403156684627830347222,6302322144247012275083208700964095152403156728612054799831,51628623005671524557481645678703634560282084207702008017622488,51628623005671524914358909051898572787691432697151542988805593,6302382011008099127367604275452088560343916092831907091930,51628623005671524557481645679190412390769724297876743659099611,51628966314606424926065011823188903056655733359742793807205852,51629064394321040342951946757398640676443485031104207595673053,6302322144247012275083208700964095152403156695626705966558,30255578934535570724319,34682797512225863112160,4863988756925355491,769322778442371267581725967759707816413506559351887334,769322778442371264257763542355621110717302851130267113,769322778442371267581725957840471466475474180887713260,1198451700629332496592531133936,2505892906980683546669371758065,2505885652097600298778958632434,4169536812676645655879899420147,295011403236843491831715316,19797969280834683930489893802907126,2416677798529620899475105158648,295012731564541987458782713,19797969280834683930549271726265850,295012731564574964215748091,51628377710591225233649659514110637819079142463273836196828671]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 19155844335708457668952346296019051650751703419870145505458359108092262037991323194454414575128084380133052064373920393526032717001526036145546304362389729068818932039082386637620579380768202396381685999575522343884504866161838258877867352690712691820444892932766786187736357936538433995764159878713101745080218379570835141957568612945360189647005703214941828218873563051500671652495843460777549629158398306828041673679878862489558088708044093555559075544244709500348447926141257941092318757142125449982005051706993895360352871805226182258090512290953610474948330280630537375828209098677099455101699284261089085632756607732977183965307141803616145053872871812728666821107411347038644258366313879123776954432060262241602581619027222253967798555910357739823022280298429178871534904087723103724454022750362583123332759511318582886990239004651930135619401657519736726961770953407863063265289512506291910111191884069064384940547224063130159720551413520491854177528007988272037176176173370117213162757850878491974258387086041949028350688144058789955926165545201009262096150774444392030687873090779440644941566725651245289641655470048138311421320178763710032987899208090625971117073346004164856645112961958793343087017686229626504238741262155440920008657280443126021840431619476574556518033844609492633418255366884662424913917374263940196406453842828317418133725546993652583062230510518678088953625511912776631084772695496669085194039990280114415908462601866946128050365688955678280343017673095680471170790517361990930269236283466944387753463159612979570854703245465403602279318023279373955414717282168506315841543305655967589351601637178750929462407380127273733207476977014871615102216928690187056654095534979934687364170077942054218632972536964183103883852593124815574089033849790576636402819137084727972027529668064699904731582705295755258654994697050300081121940206384318232214835421876929177766294489385497802251309782015097845398312993653083021498077696185911077360818011218636949079061721479992818662857419900676554104806065146198417412290556615439031691173223767070391083569608163341428228798200666594562956970793254476869923544556221473268482869702012291332062912655751782033159080749388561503936099749120324688582236216804113256577085111393812354179536121886507917477637204697592736936804560048779424331708679519630569416109832397383782330409894937279665098763367581193606364476364401293683745339827999201490423181017308608076412567995863861042190456773203760180958415118698718321642364371458745215687178492233928748596477252984172106508724630796843069764510865628311567576704442221503049375395196599526966053203611770842134089546896073911082868519082331465007616746131110038022186034954838339443322907712244048461616888554422365971303457982316282445303017123671191911760518688315672030006482210021852446512452878424724167135055355451166860595152743571562153427867731506303784661912866223360645449760083174889878338784513290258099821841323433133322336167563979807838121194300783735907577067528943293966483592598301202530585237092763211144100995558563410825736622926454613806747098871494044201597193679923085183289039286059417543763358374747817567501167841688762710679644892204794691644005579869625484557464505740259360180546705207219335555237373471412304529885921539488938360906265195060568139825177105352225452624554697366612774939763995327959727790784545511253948187808986638669407420471334419902749249198964566466987553399085428442216247173277230141608548634212477642491740760936805745043431159386102320312194465566494403664238754494076156905581586163155867341207244880781337658263276)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1733320387077744306186111587842,291385954105665107338073605,5709649615977504316222460555713318558125954603,422945898120044561437692722736022940131851534753656128882464953900,285340734711818994744170059,51628377770457621078820851148850743405654635492900545184044621,454590496815459948310566479,308303093296032159240263251,302264220284781501363099265,2476148492572930182314990343812,2416735833167861145145346496133,232516414446687964351087908269433932201289854631702806400300668533662050326153,2525695107773648276458404779658,2416739461273719756116578145936,34240472021809630516887,3773392364619938926575146669734,20447046011897116604632826269275816,308312981777792936201655977,3763492480381300689674971223822,270825064199759061132023568,51628794684087141151005772478970824354524420632437557116180249,37192960029468036306715,249913038346299138246847887147439757086,167502525477800362327216208234809530162,295011698492852656843921207,460619628919076135833966392,34683139858365310703449,302267467019816075650635613,1377629194593401295419422526826369738512225,2416739461273719753907621893988,5709671412662073875523515135925491547635226469,27156778182317086840679,2179039251643550627919248627560,222467293797830252358309737,2436525944407211570107343935339,2416739461273719729718365951853,388084079814264776556418927,2436488466673677744489534298010,422944492147350515578224921345979687119001849622266368917209782183,34978377824552296486824,411048357058066173695498157,28337333651061303842734,166173297343346817027320409715485775800,422944693014606047952009364091241229764327164897640591766314194943]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 137142513935193555905250524208040155040539087099963091295068551638326367472828792937512236189485354285972892921722061860575650136828943417835308992459848377402975399583005559023298854132480704522388494482677109990015466523323936747319336049875406753724761519981612065484315945749147702941635721238913880862855285826809823175870324941532840998961802170460105770463890719653107673916022129046442771764617135101065380330084952998387750979745957097946247708295353258832960391225866105862129704502606800155926790528813969717942355019882264078895055657985197858345847454096032711368111450884866573252990342164105831336645065793049586980636824170322127393301954754285432019733631469406317179291673168705291183414717836379382576718679972414486109602098260342037159867836019865317890550947709837330123190636797013910555372829431341152093224543191843858322919232050381876143401748880215644758894159022056257988413879620438217419257693509511922208095227864678088081781302391588986818974037385094014646792377696087999442487776068483734434101871548330506467598402365259804562332065351421860037707931777801381950942222532995706257875616643266208203281696823081570063186660645952514318019430282974179056339604733638910649199844546626742473314266145419495291254355562018659055281323987117351069730483613594914312795767684556754084648738829000645935391631669120231765187998865303643702824067321878175833541966453574435772398655214272060316962060305024080804630579064683229671770036771931267324472847181283744059561240018076527867402829257803411738740949587119202026836506147558874382207018131177530919167631388296596439558500031454847914332383672698897866738887875645033182729737100571452072528762744910054234704420766852740788053402834700460318648541940477701430781386296413880456250091668504240779168171691087496027103641825495812793105710120801269110948243614080859175840010550837665264872690470961443104710792659728562405982536132340036563231193140170758669269266442940961681701619219103809114831209956357824130920503091950510912392557818294327732123293972025649072304824580792918202902277218803376354314411605348111784759635197465481029818173083230772144621434930570014129501711624313788321888298082122086038487506868059361706670275215783749337624210911480597895907821772518532391168205269423568644606598933305197983252577177075748183974967838780876546322313512161915547828269645247339626549773541143023390064569376225798523376499784145033896480132747203033561890289151355449235614958728932756337479000063706346982415405180570492686694891586608391803292237163052340229617291854854552602394039429921873756846648844703032417732454988981851441350562058258767745127947561907720153295096533736934849837132627370731446923958890877970046720927110838553976440419115755236781930235498680064595500406303486756069406728367826038344182552777499056025503481129952445664579108967638674034140977369172996157259907396587351748135713477464616400483347179805523925122974345753723154090933662688098923726016585832228476308331557535354379208783804337334635529647637636444251107607822840692427860718712258233580891447758851324588911853028125991917066)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51628721100354108457826136094491146366569632804349678556977152,696981374102783355927101626065837685741569,1399409259918295420372155219907279434946563,232513763906455123176841858099452210456719096073873573706377570341632731420677,91546621963,85080409565402373451361176314947868692,77103986340849304360926145442464536597,277153449228916991009379161167478528025,3763492480381300674281539541021,10385831797359241744817104956594209,680636517184281176642360187802761217316899,299846662153940440689711140,6302292200999905456703253384702552766397409975721780484138,277153449228916991009307096971806906415,82955769906,658865095573719212305854200108931993081910,305890702469599640033040439,3060328028448395935792596391993,631635859755516942798992979050554796415034,3109852882245806566348700850235,307100218566825491315857469,26043881727984345999176293940336707,2268127411667122595333709862980,317311739751245410837715791247498266083292263993186377,2832520458062155433599218325579,26043881727981984815934859117729873,1125473186273193690495435806302118689965776031868655706,117291216067217618419757989511375169434893341104238,6302319152918803731445221942400016374290921099917933320304,2436553755900015493231129434225,2129479336930579128757231294578,6302292212328104263518521049222706284090777532980962695283,6302292209038922752696842380920451804941115583509137102964,422942483131405431515185628831862648377192280748341571201466275959,37045314008291889780857,2436495720228595432264582240378,28337495925805704812668,2297896001934901052658784934013,295012731672674566862411902,29856974723800044570495395249559679,4120019211104978201514768898176,32911838036754411624577,25475914766627096899847911732516994,2337507670653596706381431478404,295010370201160965587343493,28383270470007238344476744422159047824086622112393940086578393860577597574,37487080986365644445832,36455018197933184129164,28383162633512784452453941294485761959519159311384211199066826817716787342,769331183504126181747455901208613421009481630930606224,34831632655242214119570,2436495720228595419067758450837,27009258248725089687722,299846663739403243264678059,422944090290239807561384965299743893013482641184429105959644076207,230931840426270136929818801,28189921929233952086195,51628524925955447103690485110028631432151910266357060428273845,2357267556533577324573147830454,25962752021863400093072131648690359,46773628212527706754082531005969578700744889145529,295010370201167567220512955,25962752060549764262578405214034109,276876482834883922386098368,696981374102832883207163850541287111137475,3109856503562993133419739551940,27156489905753658497223,6302325137402588590669549195692203280174291063516433914056,168822178809387606603971444087015479498,28383162633512784452453941295422442267823283786506381877603040997624158411,295009779833293012843763916,2416720116099134423836301367502,85080734113695610434880810926969329873,2268172147088005049414071228629,259947093583189105867266263,2476177510334664067738701994200,3050424501049752422387882268889,502932032605588156948682970,3109856503120091105275994413275,2693894148418124077380078541022,2297896001934901068053290817759,3464734948785668812153208973214966971800441344201854690961442888653026,4209143638755366494642367699171,34481304692310739782954165007096036,301058541308287839143500006,229723062631075845329590503,301050571432054504695732456,2515686400138556622119386913003,36602375944750834129133,305895130084535885419649263,51628377710591225501258601896478115517507761735054175879207152,2436487257009826217531498338546,167500902667128020416826783050263828725,3050424501049698372593137064183,301057360770741099560048888,422944692891991427213602076398315533697269875879226448186122344702,6302292212328104366970343255092909036146645859414188660991,168167626213903181131345639724951935234,4050661917871631396599383660804,3050424501049698372587767830789,18243686561005654557808087485114705637470837002,1065681701128784267321395332142932783121537472054204689,696981372966780223431342817348940668377365,85080734083981415483268999769270229271,3423140386208717081,51629088914249694331027152342971429069343458312024370447816987,3763488853161210035830299433245,3464762926983458044621898055640445357158465085621183455988073394247971,6302334118695569880105729503722057720525590176156398033188,162184639830051325739316309040638859557,162184639830034395465161396604795722023,32617663014660034664744,67798741600669224645452894423341996330,696975391846130435672271264922239427549484,2227012519653604516969650643044061765900589,30506011840789780536712614946052398,30506011840789780536712617361971503,35273525729731649313072,295009779797257610433042738,301058836456188616423282995,3109856504005751019983640271156,631635859755516942799583184777927449516343,36749337333015270103352,3060260319746997381907152771385,28558900518836120726619945607928123,305895129976429699126925628,3464761276858046486079638354426115474130147637257806533513633634621758,51628377710591225010604092580477012559113903475099362162809152,308303093296051953671117121,44214974365898902536844484252674918008472383723843,276876482852898334854224196,2416735833167915194939288623429,44214974365894249751705042562472903095274088569160,308303093242002159461767497,64481527938966921497869624522338571712732813491945415402264923,3050406367162404153156858976605,3464762926782958611970787719808578520519935766809573906237028526627167,28383297443119549210531429668854093375481386807687811464793120528393476448,671437375683057604647930438034640251926948766224063353494144981350,3050387024349290319090063022439,262368634679266714182949224,36306507388855183972714,301058097577522590191425899,479958309151519384916859245,2466271568626570575564973414766,302264220284781517201021295,1904773562742534371835039269075164903165042422307589739805357710088934486542031218,51629113491053050134262136017912115708227667995343065800153460,188755243625473333767035448267299756405,307100218206544119538948471,6302367044865957427802948558948299654169192205171434101113,51628990804599505805971420832365352970793985910876619989752189,2436525943521749829172438276478,422944692965566190644300920615798351203283803601909725817774446978,301057360662648111432374659,85080490189924980418096507144166087044,282916093842033505268504965,36158464879360094443911,295005647204103770776639880,422939670842708403800825743013786604674693812625006341395672635786,696981373615926269470767868599715203160461,36749301299813494135183,257528356446190115056556432,227304768017763046341253522,3723878398533872664338930375060,3050512758685062296699623053718,67797524626382444011397843746247809432,51629113455135185672177729526913504766701679100305926195157402,213351479115658648808232851994165287324,310731423748865750736869789,459410703171492704633395615,297422908529501671079778720,17931749874120247487606912100473252,20608641670657283604037659910838707,3464754697251131633725906469237955785322648822059350136404441082272184,3050387024349344368883466901945,2436545286334863663240038783418,28383405273031583163224390986571114240049861655633619635969742617726851518,422945697399908596601993475071171351850910254256028112661381552602,3228128833153322900919054169003323248040125301173995761878474815430499957444423562097822401915333073056265327978468514298,1904770848313060505223788364566118687232352739732970564600612971154460564272880125,2060160738326624177591693875711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 531906800471462890532082077517947091214802623278164638478630935069541734020939573898076633729405784928474531985619252481381221189206692459142649473737896493996992407202262880008453718985376254391765589983019894919533842999920832390322808054901968851096798323559217152950603314206722975289972846079929095563823228890180466613060182563906675241396804964485199930285084305807028086953265462221944582487237381812477564708581564993900306357438459574386080383435776099843285856024210792053205415800794981130986346648951032925688868727846652379359996390568420377178020038686504543898474118264474561012279779632917942677155689382973391697978163991854237043341453957724947154103177456397435985837273877833428803890251551934133956444715195541570171369095262249583519217541405898974323835930604581250606559581930115343859485396440832466829272384444999716599651893356990379598665830132787751866840907227859332543836729391898844527535037599932998045313019072035054458567738912300271640723430137204130781560515526703737216496871647261278432316730837409437417526422246738528281017164122524463265789184273265404854629430364295241097141839840153581706891610471314992474165325209693382263748129066500933429316313770081479037707399640955992578153455751732274138105616863326951061231594105626206568434539126224701272620881370010005727084853723785501157327104427772575216332787717975687233260079145865524408240696324464578339443505416280004734557046497145149368644749814966592946930949467540512376609889159719022186927748374737879682924103968178663211346597558108467595791732729428972164313953095734565736048736344589377066309705634408667187559734435508856980797391972522900809608514119645206319696926766847223312093354123971507715137626774799412556505092032870938961644718039986511450321428527429487240660461947159792235968538231337008948719391710823805401173884969114344142772828101880734613894861968455613366643635864243995004199659553866582592318343280383867696359340783430462554503729980360861075516090132577556775629062511336010428391817421652645252810529335647096710306929911999584633585182479051442381357993532418313275799991132133532802060750711051461782124806163252524108593217387324183517503035784750167887853846644300209743818722247520834622171281477080878374748454820532581841957179955039156603116641292499667971455808893263197971224421293348621668517718717179465427728773969050799875853922643182248948245900342042982506761688073254052140421636533662593660768060018603506503057374514841631641534412754747628965932598571019759733088123253132521690501937864043541299016479624834934338054708390809521413140299548533419456118274048027499355293671720955892771479028507063564354827838335056458081650073617937487891717052533236503420290496534153465521851078385994007731983638871542302193046505852805698222831591472432957799150166388741874303510821892030203938367871347408117546338358292894107635222301123769629113490230309575484712559073414749363909478620260402863106249734833734570341369920524669477764917699440072195812334805829610498684013005888989955111687615198972980493388143390490424437624518906532289390657513841853776022277098310711065309437834262446819150954357275451461501183359329423828859508949024239882835525973362175217752689451056246951288544581368381164107094125421034418967233695082158469528313716452744360683882106591550289364085531576631095154289036304098977828448304467617560266999018851725399680409787441869425525135446063493234842653266940215844360686872571429723615824676576289627049440334048611906192489660612937117063756955541149)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51629113404242043478800439397280412915262674949725155772242662,24501794604991983818438259325311725,3179184781248305345582339824434,307094167260240339969448853,1383071049058662320987088582429912394996632,51629113404242043478811330427999731175353062968783405619518392,3464754695844987279223363152024220942361807398648916045006332331727801,478752777568851908727479227,162184964348604985494857252019271506876,28383405259864934964436218800783814560984024736909766347632009359568313343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8214635831303246667749663891793852282510119496650154833005833621164649641643830687414750363946919199661140871025052687552203864354870777519334581636183901570940611164639984953333471609784536934461984120460131397916144099031480047771468007683718907062030948738821717584842188568005511194491136542041126697140231214270692878237071814453933822965281391074519451023889167618899675298982820132566181682580706038979688492316131717196354747862269036062778113294288830327340225720101573503689733503407279323643649706850622400541797060984479016185276533357060528879274440488157369861292313121858797750007845300218685873979314720382431513784481369436375451794123988600055363254166641473941486205832315590340407321326323105276991390577300003873459514844270212163379865296677428665780885439204103475513702645549046692003766001019517610741581726483255301944229339037891171162197514659039125187184325817637389869451844956432253713365850198776497802850903488828151965989339547651646231786536058858873685359471082398735096559870515731277166706783185789906287773975662591895033598449054371338409362188276608160759516265020550292573613363976713147343766174988353651952159516414139607493522767871339674245874581900849203525140228659546373422382889503571090412400350583122242384856290550042616073220256139112021306486662767152640853950233631827932133194677312730385553285113937400303315698893175997731911341830867933912159207839485358333920536773041935092142622006074695614682723977771855814073468130671154544045389033933391878363330928648044424992802431115291194093924144504856537401082023775425539005684803304011570606914690490725863323284622564450848761618053565081826620976122612865130456832925235667329556938218983262136761385336142715671730246973069189196687192397094693373375846156392554492625598704314611100235655864927118651622122005813489091808191985959830093498185402763765009895399619239115451617783095342030404712770161750902782362893750642407573744015119237062907985711570419299913646704958389170188025097762173267725101228046212694527514467620047521196965256142910602854509580178822441814388451392867856465620602996656796269147061876480298796169733847319214325980432951181134799099214309176298696394257852872118386807593166528733794503396235271317176950415337819223578978486508797862625222071278359764063441991407014951434538489198802946657581008657842594226099714980515691928259545525976947307476148570651425395398339763627376871001444753183444874871284799603117140130418072905586318886425937895931893158103002242490052766593637871312046769328511547720657433907974098225637281819062512803202032903322872736703709459731115356859089560709289188570401914149551768781487561727304720257615751338310975092277853135656003848278782406987977710051854868839535128383265894428259535065152041238214887118893940139173426102328)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302382007353765073095756762363321981812475976798212365527,33832128924828120125821589575048408,223678285904993688700591322,148888384034578425415881143516000197857,2268149173217337386396398394596,243021246520722781740604646,28189921856644709293290,1822468997524277513199124159724,1822468997524277513190264511726,3723878398533818623346989604080,3723878398533818590357076352241,33797822254624552361210,276871759909884328860097787,10142403264407387631154403240320255,20284826335851861729320266833140992,37634654943364911504641,85080734083975374691255843334925360386,362693684952237913229597956,307093871986212386994330886,227305210955804592599899400,25475914764209097524518883861437707,307095494705147545384426764,19797959322906951497886674156920078,37192960029470452227344,3050406367162404153155515981074,37192671700111676972315,36602375751210209680669,304682366351142062699191583,37193104116061560675619,769322778442371270904795947288251529908116327234968869,3927605124642086182,6302319153284179157111501284155983831220730205581289626920,29518339688731844582697,37340443892473248226602,2446390774371855366674133654828,36750039923142027222320,51628377710591225010604092579746796295780871924626265151544625,47815762257045511871794,422944090486426177749676327965561552396237724639916630899519036723,459410703171512495842434356,276876482798848542256012597,295004614078322860752018743,297430878387744801109089592,276871021877967608932834617,459410703171527889005485372,259946208121428378947198271,279289021235282238562311488,308311652477198167364377923,454574999820965605759786308,1267801730861713414372449492293,2337507670653596717376547757382,4209143639198070324804252409159,3723869935610413561351290264904,3723878398533908750318340185418,2990941722028486155076035452235,1267792054142494204109090364750,4090256657200985375872209493329,9817805478959668766838805465537874,33832128924828120053757393903426899,20608176124192823071773857920720212,422941277927938087421046017238155147924858562524496321415380114773,10385831800987052239343518724791638,51628990831541922267279955893799948368291372032250557555449175,19797929666752245540180834546457944,19960248367116178744670220459285852,10142205168611741242949953351458141,170826325554774173964777024070156426590,80427868112026271033429461185101339999,83085512698250258351621328679371316576,232516304045706362971893275492186193082785249502212828212929646062091147582817,59819560017913150879960194246011723108,249922448552422045979533735536020299109,83085512351595613066579389929799949670,2047375332365407684828060050250197219024231,14317775398827192630992840816747663542198672747,5575817938813371564616359048522071755047771500,15416443847322498311695915800862062,211586961295173613380836719,20203716508109826863525316784856432,3464730012874843877279389728543983032838309327892205731161663604170099,1677068371670753600593998911891938563759482,2783043960411833435905317674363,85075865770822369042751486915555171708,1881890118967272017599482240381,15603719709788310397791174896347551137133886676349370477166246224172226204279644790151,3464762922363143272655925607691070446921285306989044891762001855290760,146890079366030557442249367263327886729,51628500415009914044648506990596698406897058436906784310861194,280504588657422124186738059,430393531643407235837730189,85075865770821159674155958126072831375,25962752021863695295038106232692112,2476177510334213606610425716114,28337333719248204766615,1350389322679107626046644106750268573064608,28336937351888429030818,1851340786573205404646491160354512563903908,28383270470007238369005657657328761283509831699291085265292997262700879271,2079954478262417324638456094120,253901135869125508853243306,2525695107773648283055474548139,2525695110135119790055116447148,680641838234351290371258073467804696747437,2505855422014891020492617424302,36601583168240442187185,24421288964529243791253746905587129,308308849382854663074553274,3763488852275622205095306239419,3763492480381246611295070231996,3763488851832612105955277446589,28337441763843861028287,276871169560024181851692480,2505885649293406934004113481153,302263925118853128749948354,3464762924773967288592891012266619514478696608652247975762270780562883,631635859755516942799583328910709858901444,3050424501787622185336264334790,36601799402618561011145,33059411971728812842446,3819448340680711632,22433835080338885352914,3179184780067605682460779093459,3179184777706134175465432161748,307103760629918017554521558,307095495515865848395832793,270825949751560991858007515,23319422911065019686365,275666374730075200696229342,28383027820612197653423078381280787409267467782455270227685149464719695327,308312981777786339131891168,2139381647728746745968543931874,2416716485041508486718147173859,2832519253416520878227651763685,2971186667866800910915966475752,85080734143406172115689785660422921707,51628990831541922267279955893313170542639435220534340223409644,51628990804602794273858396158053803827810470638264291861896689,297422760703314519340654067,2466199027616472814692344634868,85078462147038648756967722251363065335,1822452069906255648387078725113,232516304045719525400506440789181902397270325247807920969160088587324190268927]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 139081288632470375387700443483976784659054455991504776592058055113164395646242230684152029380906314349227949850285708551659021826078820290378583172927973671713088363803268127605236374399435511566261193145343721854036774634916158481008400098126267873522292489934979095994365266299291085932030345884829508114577195844234053158410677441675817933585102236931637445636172105510659259865324299958028251461771963065840769889024368790618664793140542508838981705422106389214270689713415131595294442368583807696843278245826992537040386488431494864926573524524729980814675709783206944693287643768198129582686294324350353969533247191265216109150805066204871473007843038422166137746107044963751602834386985725978537898499536266104326836054898987785754957460023735418522532344038947152076862311697280986448027418163739334814700569189894895364533578888317744118582423390803902552711424907321109478303212661375766196955855218772513865973169752613957897681529705170807759522253849247465345217302004948858207080424127285835894741202051216949461945434522720810952260597095787201700743315908206375627456340633894016936449253919261188634606102908609146793654597657311691956446161805897208761794428944866222270218029712023071893847683503577413315873239418812556522574653423452741355055523428887308044913847143652027456648351065241747677581156580596446676153775901513428531974980888389762147198501602424733201667533641814241047970788507222480472842759400588426613327058776336224401531230895185909796480214049275749771900332468402353288844948765604765823092571658894633059483948602695872144461581451313122766330071099934738625656243500448430659881440627027369965143647028400903432913609949877215186322310631800917667286225598222690144791020213975123593586958883108505819629743076716921987614016267060990552564439277245339792693667182503939023898160564412627279798194310073725314128668692647263992742275949914718888121219819788505644193258502755068867603408445953129487860314749032560436655901685853892821133449971289269552965598849844932524636402945799433422049402159980758823789030914600990752336428829504994219251286491578912497051393372672138787117511179970510992030171175147614763102806087217440516244556515247861292305514106615791232298868027003414942443130344772808444669391421105705494490103409132726529310871271108832198751598690151523755649205203670049405538183289992209195829992502677437086965531798589743111479414353392484373746239997669424648169361928785166540990507163587132684452947449285098409969806730126949591997634739645826161081211712952398548634247023213245482778605257005874305755616046282802986514700183706472673927768397859206829792868720268078016837695060869503196847450144721113729365543190233541110641704770960778152734088026719634029999166010017564885787119200228847731821807223369739548882340849023544485203250206222172213628607102988432643165997824219386153938844680049963048533521791237817532214152612710107337202271282310861891933397726206104220279929744874805561149282483421950610759839302149941032908057223775663555967285585363052751587760881917429321745808116161714320580530312037951843482966314775499898352276104789469681440961506683203361241968476638706737532511100953812037494993159024265207267180224572105806391839883630404168667804706591856961693987799459619203838105308164024720563599071443350249684751990380425203528209906574155419635656343165530942096247448580862056059661092297909982064002967976438939784)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3464762926782664366838438019568005308627346868947452107630915775536658,46773628196183519885818675544359590358475860647549,225993748123297664182642430146966757032,769331914433481477216057628553284280355595664601030314,279289021235262444668559020,305885241656822690489343661,301050276284162521898819247,4238861446611476676781947231920,3496097423040212474247213227697,28383337859994450560932776968570277448883245458989684587279846843683872442,2079960525695456534581293457086,3763492480380958365525756190399,305895130102515090966093505,459410260377623521054334876,276871169560024183193870237,93911471977830518446882830065560796306763600469955,162184639830051325739460424228714717124,28383270468361733811681451882706358499536946167456538567426581389372727239,3464721784346936287023062888329631592487719043467080699808643389235144,86176735177,19797969280835569518415182232166346,301050571432061099081244620,422944692671216285068829789103064068577729358228410158166471778253,301049538324314381729177550,29856974723799454220641849069543376,3723878398533872686337485447122,3644650234838854561046080102356,3109815400085126236027799543765,3050387024349236269293706846167,310731276337042729928237016,29856974723799454220597860818657242,2466271568626570575566047322075,2139420334093258508216234680284,1904774467147267803964112144558176222644271564410472282265012710245123738381492189,34805823222997214465552374582714335,295010370147117773816504289,4209143639198070324807473799138,1531978879875396119094146993419586847568299075087928401945971398858492764060576558472524603363,232513542888776141963273456163367432622686087160172088505752523828951892762598,51629113491051953785010348978735037020710023815920333215932392,257529536695491077269889002,232516856239350457007547592429266297606617900182626823236223588858820679868395,232513542619166801661478049452977582892026273721507002269334604025706705985516,646734919404944566888664179812978013630187965402102360351543795693,659898955863514215225903933273436817670049852327170999258332667886,666480974092799039394523810003666219689980795789705318711727103983,651671433076908185015129087360650065145192999154145615140233846768,646734919404944566888664179812978013630244791557244875550188019697,673062992322083863563143686733895621709911739252239638165121540082,653316937634229391057284056543207415650118908864636679804938231795,2379065194834043085583503794067938087851233873713501337277509203424406517745655796,232513542619166801661478049452978118186152233224626386666076935566858626736117,3031252380973716831506392039712236539860910989494966716377233501051195455592144886,232513542619166801661478049452977582913807003660478247843993518684257204183031,3031252380973716831506392039712236539860910989498293041459379909608601639834558457,127825671862582220275835735734068600460184675152009793219870025814798854156053307031953402,15603719709787868686015104459725170954612387103521473246301755645642182276880938508284,232513542619166801661478049452977582913814980002107676491820002143626948976637,79549735483021018678604624921954353667509358277196025668476926,232513542619166801661478049452977582892025609513216738724419147374319466848255]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3884458867097291835331775697161439867899285892363959401482984530761927075768957193926159231480648413145243155944941075614036668506469458272475038747059245961515511778475275543592248272982755159375491816037293565900938366669004587750037721879668453364866729524546855497936998263862943298905419067037595768762069723692910663227584331262968607630746976420105683088412674945235031262450978268899681183261954831872110749658999258690148680594668966973717041365464780605688971975589257708309957291382451618756609691676114563750877601587833876032333449888107695200940742099527520569203604363298066763808935123524989094157959885606522724079708966513774835836829301813658300618505456501899140870004654350436397072248457954350622098118547324807410527108758661972584442177074450784396123321667201125315648846551289309630321829269778643924908214117364552642478950911548164354573046732224754390748400313517840178065503221263322269486948778233000658476910303688311861261171018001609469552452285366896137572469730679334934295853768307453880531827555563797386099279255009844563541582980152492484084398411483613323471757694382978453807046714890873934137010767583393296166234138027431898095096730802854959351897698048376811643669199064319640460565917506179970840527882198719597602825163479593974206957441210815252584821301028602197515660179532620564659516119846202528357778037303093784476527531234820625397668743354059193647797105598282050519749776340793778064847449349640932287617216345949152143711206301380708184075497283718175073744476504046203897708597939502154125999938220161317838215443110438628091050344586182722017584293732233171757840172218894729823953973970681173621719029219156112576195910106836898982946832989488644291398607835304613823874302424181025145589137429234410816193109658355305022518180878671868664534218754462691444392319723440051398798468946121000809744077829981599703884235090419997659014846961251818317453091908921235557527874013347460932665391837486317197183363506736394330103776051473237835694195941494464428286915803563162639767143561972234194801581280352226859355986182299188980144109833829052066603331346500964804542391119544191571699129838159336883978500287675819297801524665201707169841108578613925872037702666615516914285565936582173833147397576386526180797070310463627746093578218317144998280752474229515617608002212105374378933806688382195187488872684604732599332774603238934945009563988621109189254169707701337527040436001200666624167116243238420013045154208065134064009753319731083855251189734077542578865235846334184363680110340641313387920459812082737415773388193277537386982687332814725561263705194710893612471116975522772989684079042328074971552151199531381319853901620121047200945324960037999227267781042815659902912255457750704852514922560167449495313470855278136699125265876099202676024965167030125783313298087355750797897500459327237178908035308991304145837638990091869943928274259981570291448538621824401121185795004339030489029768843062059348075206811888482478453506484978088066902492338324131958604149003833307506588454699849730538619640)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37340209683285479628802,430406665797251917004546051,3050387024349344368883466543109,308303093241988962637881350,14848506667860637198618251117600782,3109849250008075445639590813712,28558900489821458171881489800273938,1904750941136214439210828181118795282545457410097836089620727859719335355569348629,25962752079892577376419072032874518,32765309057824266592283,2139382853850607218198875578398,249905248999749882156749770228532813856,51628990864466631153108657765838480035768524541538328867414057,2466273990020326920764349259821,411052931922660649335398446,5351972353099607171541270991201955149005774111092133839638532016250960,422945897874812338862690268968370716743881401519043224199530717266,162184315222353895374032518914072780883,513810151120622790387408981,27156904261108635738199,485475472787466374757477199922357664141879850570011533743380111448,14006403419806988611851313529730850123810414682,31436566948994058133598,232516304045693197328177869579976446700878980631791923185510142432515489964137,9024387426292149115675112204876121785485342576423749034093,232513542619166801661478049452977582794007004792679189493835568880368929087599,28383000808003759968442144708615492940648854622528122589485630944295723120,1822452069758609631605758140529,2337507670653596706383847399538,37635645818847963881591,1881890116753464543982989549689,422942081519589799778539931326427853006420180868306804841693749370,304682955638128525574447227,232513542942696034895840239658116770984920397606529625743201366646602014826621,25962752060549764262578406019604610,37193103907133142900868,33059303885337755951239,3763492480381408787072150282376,79750602738553392463047370183496998980727405975375796794171531,28383000808004563437464276032146946401680218366093804499961788878109974679,51629137999004331044669385118326121573186076246804925766869148,304685908125993219816988830,304685907621590061551493280,304675872592813963555414178,186099789925761307277362402777020768420,36749301304219057397935,232513542619173383679707349255347784922566343021701247226779603147668676059312,51628990840523216631384389723608197168369604787729955953221814,307103759260823717947416760,20121962888672446874397580663234745,939963325915015088207661197750950611470280885160517825,31436548934595548848323,28383405301008174259629852369473516911775965504149627155760037603283738820,299844891680750355571581126,2456268906358843221427883909320,3119763659953011008935938629841,3464721778320697911757295343500895922060579730620157557772790888046803,232516303856976861666649468336904857547153166884151159225354564033765705162970,307092838319823579690934493,4107749086650343647,51628377710591225010620429457321466352941816964372899323879648,4107678717906165992,33059159596418252710121,6302358062110091571706662805704037056083556754814255145195,31436548886215157981422,3464749760737459664117815499106428051807299754703481733348842033029359,22716853391916786698027702912458992,3763492480381156550302202994935,20122368936631224314107737525559544,257528356446190115055902969,297422760919513692418056443,2297837973052711591900341215484,2456294297195670428757219090685,2525653999425120277486674518270,301053965632928879660015873,37635303532075701674250,31436512846421143691531,20609344882262342339394971699519756,35126762546024131371279,31731696813386354172176,37339507038180726317329,27747164064665387049234,36750166096499361030419,287751354254497071139168532,308307963849053923833487637,308310325320560923475386646,499298908349729660140626199,305890112173789270858408216,301049538270257989645082905,301054999191141112865399066,301054999191141123334381851,308303093242002159461671196,422944692965566190645282202414499536924666075831270653587021537565,425564321925098646422987038,422940876193427030346717539660042715098165768181213007580755304735,6302367044865957308017572740942376509801048731240711495968,3464754696045805464966510944498139805115946252354721106716480538845473,51628377710591225456657108174318440718395710992504138171687202,3169263123504034425896656478499,10385802025136883935279261779665188,370025925411830667908495122035185124494738116206785465896178225298727072112933,10385831787685474004658636735684902,28383337879748540895408495180897185928968168135537670746135195959128662311,7302192384999163925776390898786600,10142413171556249846133802480869673,26043881727983312981501561618964778,3464771149885390422296453737877331862448463076124158295930025341395243,257528356446190115056689453,71786750255154611560057517348058439982,83086648671663730686843616574586233136,680645826567266807663659115866879775744305,51628990840523947605384737714898896415426957513925040530694451,51628990804599504958532214253190489156838044213166895147688245,10142324030199653918879105344381239,9168609895973645505203130618913081,18700092838613778522039031681357488271715711299628469789447710537494166244876901097787,19489302076080480957100063081004542827539189034432605556925034509332996517702874112319,81853548186593037870064481060550849173017295069504,3763488853160777663870545043777,221259253493999756571615554,2268149173217337386396398952774,51628990804591831673441136365120125558804558007317505158586701,232513542619166801661478049452977582826691393117037611136347037352407616135502,3464771149885390422296819470098589758672336283956453743420749617996112,422944692671216285068874423267215062179930405978283459021400088914,28383230020207781811254027473823086404229556248014286136573758769020182868,4468072241212072278,2476177510334555939558418129239,127827554245529961240099962402426249675044377355014710273136487645589775244634545179763046,51629137999004331044674838941604143279037803133773265008763241,1267801731894731082500184088940,307095494650952598994854253,2456294296310046483452294603118,307103759981399656179081584,51628990804602063523039730706594701985394112496754463895626097,36602375751213432480114,696981374102704114470388257062384223166837,3109852884902137712962876285302,3464762923970326579060639891692111061425111517566311462149768808407417,79097828780239495008063209820724011386,1822452069758681695797402313083,28383337892913782434881755264799536936323403500224754162507777315972751745,168830454805031263854638360808197104003,28383297420074449834976081046894840669435746799443405109343519050260980102,3723878398533872721526152503688,2525657627235740884918936084873,276868955662447781113241995,1219699623780636522025046642337223026581907,28383337873165919941724498239526668349104832485964265497273328705652302239,11463938877182104944240455710536599734515573159,308310325320560923475485096,3464748115433646903008578220682078992160354754504791959080034727535040,422945295886124784974644927424883325771949270738075430021821276609,232140323812314550784958914,208709404168017345586471024174850023875,1904773562079872342975719685689710256669432798774253267342055207441866937435857407]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 858266126497398525591734705213463973399915381390026137233331978673388920762863133454891705335834498635494302023929707806139823450935472227721832525361165247500189597759140026569794866813032627646535884305792598532484907592839143112721168212225813335265684015504113499533852668752809470202908669163530279174857473005715688994102827566904558918405302126304134887263836793650439781142388950209534124913827080512958979694946493297496304119390045583338961744215694846975693505164271926116830250583914633673705912854842085077861929498744031750044053250479581463473468698860565669125086028060450481960471662311892740406083858880983755106680988886119677044212671558462314347621938034181215682211856000682802680449329950895734721259805443240762517336785008151898162916238399366990567861039198624377155874454988207359122258981535208557405018487334403174273966987304733748926939446542099916077549925629039310319293811406949533018498281812374198953026207311504339729795470018739990605130758888707335631004598493396845921741375266646317108254884309530736728120367131281858418997077753276248648944198510428088931996329862470626232497937833241589608603756860070876133114693290369353783665751962629266180428962562247175933477792577305987336682891104483038158203318610713635241017633008440717907889466440502675891944629933165303142471996192915075257766869072221219290634510565053707607249026445406788418929274130754479199169197687159261451758316314161604006369729285153469752397104138731976265506102830274183716636782263870476420002510423595452481863874857959084263927799344536360343368841220509226270663493384644471866845566794719480623390253726147912689117983909685882834934106554298791699140483544063619606398437654167931592664122736109471948291068539814379066724207591375512318112111317133608187878917166054083715951663054816700152796519353512386477564100231647139967549014044478137048077530281616440990380611229702759326518542679863385496146891431736893029889273995975622645402630576300114481563962303543933375268496821996168276215670678019419886997980809217205845311791561077731185421972952559333290826786829482537347901487054847943318245533042831641565462087951680593706154921337561196420376209155950849846173109929953629603574189363336959720619895491876443128368279203239038782798715201052541426326158850982088015584809087356809085350784361236797814168291043605054182854504032314714996932162228698167252683219671013675328795653732242880413640891183102444125834878537572300425588405342341835286965246271243221663196207323932122243186400951397346470619296917422025976071881572969457840896703939064284625279094052300974763286393909700563496871586295546108860925801175316301891882819652273033135449106431160938727109349441532994639529453391574920351672033671301630166439059199063941242202580160424145698481137922797496043973566415622122224841190168069689731412669363241829896080771563420038992421618252248197853166835471413623940736507225882455579968490769742086666400262755131606067641206259048389863435559763679955986979616152683724293459220585065289138893475323675083456360621621616087872933429158412207773653522983367672736559267120758916413272017236952942982813100597173050056682293769203016283620418148421093754776450025647572933687725418443085900388506086599895112415482894506505507662263565334567473110634372841545966743797581712273871058274288888456803244507351745078516082288501587468119710465226692178154730699726031504742630072856213965769866980599935242251426925507570104908276159080708087528584001521331600602769929836334420426879390608855535213819973622049255035680636557830)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10142205174656370341023099225154091,1219712916790592715958150311037638016410158,276871759909884330202276444,5983413398264979572278101462190435237935450812537210577507,51629113452142761649594748070912081747656562951773452410200676,295005647204103772118819429,232516304018739832679182891964331022545534237984918843256453242619115198653035,295005056854223827994550893,276875449258699078823486062,259947093583189105867465327,2456305175609279303395256869488,166173459780896683451999504693614682791,299841940598164860685460138,28383000808003759968442144708615427599122110253440572013614304614085173932,2268128621035718097731423150765,222469359995307095705199280,980108931290323318917021862390945226203825,162184639830051321607119529142525272757,51628696565447985556628358896640531639334828378142181936243545,2416686261896018120986900144986,2416680216823981986503558210395,85080734143396498348309954738367800156,28383270468362135791397797153165839039704718095117773758139335562306691933,422939670205163319306310466735949209235910611647968438681884599134,28383337868228401688283931705597329745765884970330608548336649093097366367,51628377710591225545860090299697437440593886414295339439137680,422944692818431641251994798817681586899917898715821748822732088214,85080734054267234994841383487504130967,2109692848188682590625582424985,299847253584602912997942171,51628990840523216631384389723608127838888750048924251375182748,2139382855178826843498389611422,51628990840521388327041023422594311233711561847273257123881925,422943688334938624296390615298110033974104380184682281369647621078,28383418772752176948753887120171324623653210587075287075942999087155422170,3464772795389947737516184918681193023632641592189990560390718896382939,1822441189131085194763027260381,422944692671216286165312829024417747200730956561553395615169684474,422944491803960752695268353811781836456393727863885836397676241919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5125847080208725982176820385075232134268053913631489870620756346852491167654068232128985967494713202985009334436769534341799166305778989630586618161813362592316425156036585975942340508275556741540737534841208763035518802705778569388773737997961997063521130800320739395417214281084721751479917583664748929075190640012414292487901644336277751380573410695654291096395731530399809179119350499858707205859190521155258390955609424016617253087197893172300964702708254849576625333370133416911779737203014575963286481158151756820277217073143504449765766464470472369324249296921710946135114388148425249438329272405136100682086844616158605509688352812113289786370983818104023404339618400699211265108472947973455097105932677947057647119529327622407963778870674590818104793134971210609788792930900796861813765208200085337978007589269303814228074903274125212138894321014625630978465213092978994045572807193130012890500357927720835057066601603103634530294993325169475500924733422704415870889455442234726709218297359079078490005183091441044531591357238793030030362993565050075131544528961249713432734357841102354022850093856364827208957361099791220136159651588999429520315987388741328331766297348364865231113108297203540927473013264478794335891186601924979808479895204865868301104930502721604937082163512006172843148769397401049179851498028071906944895426930415089140831368251176612540251610413625825103912661064524638776543055685259971110278299734346352420805411458277934740082902285097365319928757185422581387355937890135617096221746424212670596659583873737267767408034556755725537358974240058111174584712817831100953689013872094278930282399958489748161087296100213742567194879490443461408204447005878064833859732857902116617698546632015272796522573494936964792247176407335843942181596909391056198432388280653781096767270251802662364394935401836805640069980952281807632358878936983447948407882346644993899625860397385478249482080323409401640326127807032931501216088062385191949928331821181064710318855114693076071393443410587131416626581895047315020271154873093750911743968599777680035405643454913014486418881970473385111305384316920719210256824331535641715809340826794530538546036854505961657092299887324845115132570203746994800815833654881907796401794677926918269884634423432026274839121273032459320091767935339683643451506629342079220162851914948800157598439018565192652873034746135168493554377789157959925559284605598755426169405525971326268337865039947078328331622019835030305304667534817120849440074071401745115987741141607022569407634690181950624668908184191065413482470501282799087806229368638339350157670958322832000621025378478950961743032890941953836553613466791071215240006989729898102055853137141051461749385099037567316126653978403516461811503257210077961944518787470552489978379632127817357182562174521570515091141609325228110273895711080735483502242385033060064770093085585659364328861024326637860257360379100417189364038389228668681)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2069125490060475883376072430736828223792133,3464771154908150816187229274695098644041451337034493327712021300814861,257528946796050267701945359,28383000808003759968442144708615427591148283959755326916787000789019272209,270827721035500162018747417,301049538378344382580565025,2525695110135119783458046682146,1238062155109366094078000538760,24340010752750362510993420037792905,1938410545323262848902126572510722506499210,422944692965572178783401148571800407293724600601241588411399578841,257528356446190116398081243,307095495623939045312996651,301049538378357579942176044,422942081519589799778539931326428826611598757719902365305720448301,2416739461273719729719708132654,24340525741858417895026015740536111,168167139000263391359748757015391905078,2297839181092961383599183144255,29856974723800339592255804840256835,28337441623105835804023,36601799290457907307897,1306838495002627783661404677102453683692924,12133042793893494673844923473066356216504132989,3464754695844987279223363375031672927667969461558457365105492345922943,33060024428307821405581,769322778442387607116864163741593291753337301765629340,37634672962157171811742,36601799290461129057696,20447154954256502023191889649477026,307093872112330767941445028,3819448341754455462,5709671416650001182430174320750046927195121068,422943688457634058402503383647489772195896340709789579220830561713,28383391821036447524271504428103711681945551733255302308870326332847203766,2060145021258005580073203574200,304677643984518454491653562,696941492394576847198220270895220669949372,301058836564314606005331389,232516304018726666432669569012542389356753146171309811285255720626763941193150,20528274684314352480884928457844160,3179184781838330948760569816513,28383000808004563437464276032146946401680461794641263759581169658870801858,297423793973223811311674820,297423793991242609478182341,20284846164660682256897749648844230,270822702007711314342684104,379619974628471217819821513,213349856354515998466567698872810677712,37192094951268534363602,2047347418577496177410013833326671870895572,186110094350560027158496717833534416346,3723878398533656460770491016667,308310325320554328553399773,1017791214227927064858658581561290757905919002899260898,29856974723799454148540266781779428,425574948528828354851743205,232137076788919857973077479,1742394604990721202857968245374876093261290,256320610803686895212602860,299844891680778949317240301,20284846164661863190820631143327215,270825063190952745406735856,19797890041791246993900453969012209,51628917295703762808987982396647385314767396732050265989359090,1017791214228106744583190388724490879445228463275681267,2466271569954772120498770585076,14686138447473002321983193708701174,253228318989209752806616308317693289978,211586961295182409473631739,3109856503562993133414639052285,11151712112845665327831285289019641981891585535]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 282885619243580698596732399792247394290503936243729751413689596316476417896897012879587277218900093401837572843567304028728056945479214908101808573951879146103650145505957420230911162939292477881405406130891025706926647071900026367160885549153190098954801961505412160377140104762524447004223406349973517298692532447563476247205037651238706589811832907816279359953246192971931288852548951286393073029494883380900193093360128990021696171894981665353445188161803744265062121134517830509885830316406116535325881186678584851209513168083667785297077294655686162365788577477159024930865167648384980005152683542615361994532205888525378080916043972315035256450102176339733238288844383590367028894741219581598213941735809943313975740517693117498431207414021268889768221281694940668017611724557618181471109430155724502677044452637443479784809792602103087664284371389302130338983584997633770801445018042115015982767065929150636266282048557254618511588092654473075333825064868730909062314101534571913570616367001557260279011295089234671205970179957181607711908843834952014306343162432399606188628919449782827016423257164997115484729642211040820940842959764811205194176588009646627766460633715978894829812035181945046061315339987976248472792374662085292680528209123617054684395304068810509903927261359311026838550108204081407696743681247308718164076942345850061091378811713925668949851625126212582114783536909233058128186132119155508565430597251775344496338468057660589557679285966200229687410682538817748695421950579369947414932021913919141806253273695645031842992429772535180947476964748894468961404171224845989685462332036843107845646237883929259193515603803492480771638765413064085897112858211979925923798053447762719792497141320816811754440639471682181995670745369186758004620409674510985336524271282830943162415335007665238095618834257413518842148281178743501694446690112422587266507426688326038952186135448840009284151680520697808817527018273750802137301342001649186441101150768396755270816258179352108142205089007480612173692731457212945175912057533322060094174115925121674804633500841364611768805974441651602537795475505047142397811702757569521605697800936404216307373615723983277921704255573055120734242468818911884546670895358423413166837621609389647073632361883734785955696891781176597373236837586548313734194207251817876983459358613755199061890832821778215641164293518987588953114721135610591963707733495775720356932318678756634264187505410165299012958959013948456380313043367431118538901283708039674819968819593416137494891426521910118860971339822006840133413594777323937714706293687838053045029708481270516483092488159260232826577547435151261895920815182364860981857944528746181243522303164888833703094597011393387588159868385806146241341000200345606345882551315850413885962753191946547783545808454093826028262703299424026248215405504161758871245436820886021400162506899801809675995233801829436514884724208758076516366150461248363588017001793029484225426329946832262175150354180065247838690881944250067464262219579256776553252030766110131544421212210574001494718354113883108445787579597360016192233604543560542704167124562910272350035620536556754472021183723468)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [166173459780907564964967657078699664898,253901431413351854534927876,2495990595001978371718526412294,83086648750900355681845256570205644296,1904750941136214439210828181124783420664289219228382420112159259354584613331871242,631607277945756658586032111525663819474444,3060294170850177880286506001933,257527913670269359289574926,12133042815827785082950561706269047261133055508,2337507670653596796545680418327,268413411801705195739522584,232513542619166801661478049452978118169808045788455061092851723949249705223706,2416735833167969238120587765276,14318407026049481629844376046253218470037202462,28383418772751976081498354746386914552145113500042508070184693469925025313,422940876316056605534896594553201018286462770935452767813587347010,25962682755250377431154673724073586,14318080321078109810538106380855798781716375159,46773449806549502104435078530350984275945426691736,83086567542028948170751430060726691542,769322778442387607116864143897075224909436447359215319,769333375756538617971183339257790383946912018607613658,308312390509119293929662262,51628377710592321805968789564400058579744865385720015642404704,212686865038518680231740483573186864999,422939670205172300234496324111563413774821288779499755139183650739,422939670205172300234496324111563413774821288779427697545145722837,232514536902049257340816400782143253210887188766520942388064336986437385955303,8578235638681485910166875261904222495469720894475082378613283573399549177148876914889629655771120,28383000808003759993003985212216900631712065454913136730563546297128953855]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1417084130548052853928899085830037093658518727901193675859255830380815679567690354040324958955347081291553819147294480091150777662889345533870982417824003020167738845799394304652827748108956357377300949675682753217884519823572993951155782596665881064357258234901123188740325203947654329139992630454225692415350274295592537607638778987036786974228167419456418006660656404204589130178249178372342561148603575148856013138819367751097837492436296876960549691299354350019112778003324617796295771075510828761078189170948730013673392276706225207284236536338602907413990390332553742977745691423692036318624086405280184016178575001311334469729069751337103912278413729057858619270087749895563985169684633833258985732349241861517553432773398069279322999831856685736491285746238509426506463815064160936762050637690979765446169371491109098004502227865281713427463269600617531655761355828039120946722560644446568377490111233219794800399002851513134600155024246220522723851825848748696598957891591361341088674117823165326958333158027749295769212368298061443689850900086846132764989777097429121335553518211210457499799676819305662122510715466277418535718436708158760273132325621005969709995604434106064797226140809521949779768476936588670606737016114920945959943822711813775126594572967532286779978519566145251202217076764077007317791089544039740252389228428562500802358322116455883771538937207646952750371805403479926565490477639466410037323005803409910410871269197718054686584362648179665021416730104469703368607249016536906008389210483953302860246378462805975731066587850806030274068936432143465862109698061043823512032507983321978643163733048548448184310632009523760423095016470342899555101709166437447487000974078521999005428056256594054405941046081993059273601092810409153473178038378903612418884577573157219611969732663736828405883602092692999467143065933551493242124478093072430765704048607620348334389133345041697292432702177710247328141000952905663825524498267083867542445341073363272660762817740943396522231608586064751297481568747525473330753230286640160376050330710075004977945339659564659430708641318915664839433694675282343034311257790288419692854785503890884518284718981943694666166748042901440073804092382441309328722288651633613262298962972901902011181565509961439938833999559304038123399144586393060778789860599538965423594529952555746229057007798395595806790531138638666788564525518165289633781191401617289484163829373847438457780684611964974070407088475997288794286104707943264591909012553582974212598807323315053581204738792115690730273603310282777337183326599155374947009152261172020112505612448063662410006308913713478873497490904520747343020223965369537546482198968478428878190137483944919684679400133506410348592823742449569965355695313934145780986738644642477494302313104019506204420290002764694933182821056744036574130026461943781454055165643284818637262939381798542743127609579072967559740452397138220)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25962722369331634563323470496049263,93911471977830518446882830065560796306763600341104,85080409535713575534448354480558090473,3109852876785516261938224769264,37192960029470448068912,27451890063096927398193,34535655960183509002546,290170534095339424681732403,304677644146914154834733364,28383000808003759968442144708615427599124300991394897737955884280481720629,167502525477800362327216208232658151734,671417487764762657520988717551338271204980993248174295828919658807,645089414847623360846509210630420663125257219398037018015341914424,653316937634229391057284056543207415650170898726204917332084959545,640152901175659742720044303082748611610309011801136278425296087354,78947133716423897325276389137326417679466304370373823285045563,80554071760682887600818351229667580281988507364156616120346940,81357540782812382738589332275838161583249608861048012537997629,82161009804941877876360313322008742884510710357939408955648318,79750602738553392463047370183496998980727405867265219702696255,370025925411830667908495122035185124494740111022334804245267761358788507773248,28383000808003759968442144708615427601783081501523223613768740073761810753,45169180348123860828673720951560684142424086451023616442404568517911030082,35273525729731376752963,28383000808003759968442144708615427601784055176038534728005371355423222084,282916093842033504995944773,28383000808003759968442144708615427591146742268827555576302559537283115334,653316937634229391057284056543207415650118910045426494096500500807,9735180998358568415899337180602661008389575924728490764616,28383000808003759968442144708615427591148851698857130265667362958057580873,34978377824552023927114,2495990595001978371716375030091,1306838495002627783660961901197088123169100,3464721778320771480522722742750906688372593256806070180271850682198349,28383000808003759968442144708615427587159058202231346373759224716841855310,93911471977830518446882830065560796350747824794008,186112041659878626689416888997833353628,36602159508052907960733,275668146175924032565717407,2786699488504505026771810119373887678564062213175419465532011122649106463687748008,51629113491050126907920115249497259996957062321073864593287632,4314014412441109861094756648965891633242370467557429234681481033853395,2466273990020272877568820816340,696969406425897053925368457537443566365142,3109777922941762106782305298903,51629113404235101212218646418208801838150385725725423948966378,3464771149885390422296454005486272915263218460842952948238470792325631]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 21401339301920151966205870894090694459736465584867088930604948539737702508035249685634546540141661061766244492858573248238726439797010972134905219835877880042405374196410709213209193484389454762870896785232596024005823399621662250640294677711293171004255428303561998274471618551254042891576588734675228183587750153467426895450038587432368435010089681970761112528956868000029138981900245171327901086689890173098406436935040905774255446099088577057245138832833359201738963765112160482467054739763245477582158801268107542282265140460714986799786043452597619322426624970354249897257499411682429467848605112765767516726250569344580315868003854283519529772377304938701863799981102912864689829241853859973577671573736527187359086686293308992779636751863866754745419139057013293697585334797953796356144083802173935397814464744349620158817300830363109269455722559243771466839636859406842317533318900121419625826827978712785547791023932630723156851002927252824743664728255949051151509651597953000779013510472004863080720293742787847227152029915864869087316741994491031262296914456870041190347571804347458275527465869030906000158312728752957466647441376975568710103010186337695701310115462603223454183213999143038510956335431551983474373398119522368898497526430758864133985973224107863852392285341123212168786650140677583870985590934451161881603924417762274093226944363548075651310920967890457096677452862853014917458175816708136597293623408207310139108415382511083857393892937763690319797042200245028397966207249143365483148804815688684461508276896201319209858259529417220568798788218936096822376288504096618303565445259805007017919415195786780978791167357762015545837164715422932848561875271580802215784473250485257364163802310632030330213532687001595781060089484092286144140430829635578777411525219666713696256603979182456176099720683233443674588920019551055953843611859362516760447214284566540125088592394738838023379454794093051869186233366654435621541275601960314585567520710201490377115370224314628436829259255096295799471946597242708431125744093951328967728822220234116498925071688195903705706811549982369526895821396489537966708002390015532272219141213834825039648137611280020854833773148797018420254691696445243905612650840855921684547729188785659079005084879633908273554332349221882885763449181090279569369791625625529410844892593339883726790050863195073913877446094096186625388348895999032581424563206117603481875104836295102138677361030941299809146285636713589002254852976224457745881069199207760442024845288256616558752079880252874150485378154018768719591868596571740003660855460360070462829409394709309865510045643948786781036601319323485001559188286560226726842226008352348712419910161593331802448039876703835118377624923359165509938301898348841338745449566396525735370829835447870435225679484601104416708170818794086590056436546432720904890507401345360722807217823684817424887940669373821675057256607245877441494504079512610519659371820635066974307340898744109398132561432028729397248311997144325225255538422694567494764)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3464721778320771480522722742750906689346228141108161346480604379752978,28383000808003759968442144708615427601783081481695629179927586365514066451,81960142549409504091917568060466097559201781402351828716661268,78746266460891523540833643875783772354157375414786243046058517,79750602738553392463047370183496998980733752285900488568121878,78143664694294402187505408091155836378211549292117695732820503,79549735483021018678604624921954353655419067279554388300311064,78947133716423897325276389137326417679473241156885840987073049,422939670205172299868496428558461262891408799257933849046178769435,3464721778320771480522722742750906689670786313683548483891073871129116,1904750941136214439210828181118795282545457410096781216137524235793510938768976414,28383000808003759968442144708615471162579319031504331550696300754458290720,290413231791265025095642552986808759384441212332734532686774533141666571528738,3464721778320771480522722742750906689670905172856266410252121580939811,9710661069704714194165603628168256062928388457169170115108,3464721778320771480522722742750906689346218250887949792808764585421350,28383000808003759968442144708615427599125436885565702367936205649646594600,278653097728100098997936124821863893743093480164236870248160451084757804821036,422939670205172299868496428558460289107980154933061109535977122349,28383000808003759968442144708704701373939055362163687347852133873937787439,3464721778320771480522722742750914665606737803425048842338604313193009,2416734624242149630103517407795,34156746505225290970786595963873844,1742413216940832195155386025127122006190646,167497575985470776953927484035549866553,167497575985470776953927484035550784060,3464749758326145240631595150607725209045759440663986656551883364543038,67698567406610965396482654490938279461810883413894273437936191,2416744296976998177245586827841,6302382007352917612109111370020896925912146613127963486786,3109777922941762106782305397315,24339961217017412576773608484186695,696978715159895061379691312425173833919055,9710661069704714194165603628168256061452576904464693635665,3109834742898240070094595467859,30586943388243852857990029369289300,10385792149422749001145461331372761,290413231791265025095642552986808848614649914262536606289078493560715709557507,162184639830034396645680959728705973035,25962603507745049944881226211928876,4314014406414307539446590910362609007901368890533725934395530392120109,6302292208307815089441107207339179643287437134101919214385,3464721782338263719726703943097853721174841506588652374235283574926152,380875801507918302770307385025578320897796415234949808260625258313834507840329,2786653348949396093474473661298519523494722443661755030569273343285659299867667280,422939670205172299868496439468102310054799743888486099199970421652,24340129601038763005572956227251093,3050356800613450082207563688855,40640947261058551519013231742541154782586955220545988770633422199647022018,20609394419208644753411334786198473,7847137497564315648593512835096787321281378118992011897818,232516856279795310910401429692490806995638679491745496572437909039256941538301,204721720378764436472322400923277667327]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9126011267372819400335826434270107262357595633063485678571851044409593309151332670275735379793776603399428592292261760127356839783524912294633875224351468584041205468398083107241938589857248189824350465131565532084011707925602262070710874676491718871828541714442021808067536924639409845506623748112827957909564159733991239325048441312109732287196141199564755155730609564361830991214441022689991096072337897570839865361258746021920856375434258352374261920722248348368393647395662218757759895624475291356164027456031639340999724167657708152782371659821855781601312740159454154882669204932046067802381095689509006339609934369995655001157671063348990598201215860090735091312670460237414251113432540024264673727206393048489150006141401219143368951898960474888424156214596439431237025042111363401953296805344692308812978834623764893064801954368283376074778713772733104947966085136788253233982122377445051277645082042653822511788983075450427335282339591019359650039867257145071909354045905074517406441968875481281446123297648591542660670379944594840193407552537755394759065687035901801575817297345206460825229025281980726598403946371057267061623083274100474777757487058812129122179999775058209721381227723286658245929150811228665798473635725978266384615115055163508324052746844055393146916388778326382390824006948409579379144677435796334220725143046305076170701133495513201636226122917549343819556941148549736421553619231113856059426506929825335331250952567340650412384132216147065028720404974228362485821816718088168964951444643067099984029003435180745456679778197979066510975124918654077022162223166272546087890847994434147834493928276708243312248499384208647134154956357652724444827086202748489242600543805170064837040840995603652822447897468726986868807779925538578894998353423070200835306279911081145598007354010967903692757083994092858892535574955587446413654188442000352295048807297766930456109311647577298961250616944471453379240278778744465241490593845896963593689138827575061639589216189490626949216883653629614365368707938103265607243629035241023819712456221365904916476978379600257213315477308463584640710479852588179388879901798076959208931939721349324232574083090608015293892900928640644217956551220227651106560588153580611646577464754608158675667416706331918751320973160197471089322024377149624887407807764055511704709287241943559386448079914453137477285565011496822079138514369553361990580313943115524551626131066007138687465247759663621112849931866437670079385551610710053756770692606019010352265529668424367436573048272445629991877794772205652085505688709618614829406878520201909116453613104196800715269504684913416169887317961360533069418256124500756035426695251884003342243957580100901024492434493275754445691873484589576108412135446288738739999929587138399313340646041698808744632968803499427422800191962441854013473023926370817644080282485236586543446778062089933495986965254752863226389695109208140828016472669745526793423937887238741734586259899068789227203836429423737199076630595286860132)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [301049538270257990450392085,1377629194755591236724185251129220162792579,212686865038518680231668419382079171716,35450833958894656383745428831397564528155507082351416413480572717724642514,37340443892466804993253,3060328025496574568637892537601,28383000808003759968442144708704701371280599370593855602044519753108467015,1385312289579313120882818903854111217992859049099208222405980700181611511836546972971182468486,51629113491050126907805776386527718461730293482837459762326987,6302382017950454944800509812808559382535436216166681849304,33832178442429691468968392284319194,25962752021863400093065534578929115,51629113455130434364418145949590682642645222198014885731151329,6302382007352917612109110396346356229865013888749529378275,3464721778320771480522722742750906689670647643845343354350355471281637,73724585072582178929765012337217639221276081427091764272344550,2139382857244862179753859853799,1904778086202304015979226348713716860983134478027817594455498929189124755066105323,24339961177118580614623372737949164,140913745681838842119676931588005604845,85080734083975371739830841334800854510,6302310171625420832586843048452751596309790911018067996143,6302310171625420832586843048452751594243755574762598215152,6302310171625420832586843048452758851340448124689880362481,51628524925955447460551418253817485953863510234366375928180210,6302310171625420832586843048452751593210503611702100536819,51628966302633803334622515457536391713096540706658869201776116,6302343098892603641521249264315163157942454863550469287413,33797732176031713471990,37634672962161467305463,302267762221753456221335032,6302385009644083379476243300576919137351671804306430275065,308310325320554326405623290,276876482852898336198143483,276876482906941517497282044,301058836402119036642307581,280504588657459513487666686,379611415068972046080716287]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1561908607977103384899436259253986776049977811843990936092579678176754108488612493634091819166457436895860904977683860589896088046262894756217588318832276008928378221192861333898897831229667234351965071612905128257482946676311424292898098767703864203903828911625817254801042634080853304503183839690131480699551943191665092591507895668170752018073291846408803211887043550743387860232530430081213631936465485870500101638797468071967192389948532836231650705969879436908062054199131605122072002539982490656930225267244855614632440850683701168783545393286897278975592158494746451768427284679254009326183122610289172011557585652033958025019231320384430096953272762225704463924202691125609849459704258131146327657827089071908746301733509250331738090733407890611583410741420547204494949153676050201417386613460239808885073525211348428158168511123730827737785316728364400802673801377257033912901137997303691170652167488967850789159629277519211719723174047691817759741348785235493771350692645817386133887469675284616823739697883910764355772813264299555201584178335821322252164145562365971734879405632902897377356025940332459440655155993715081797672101427611715331618868184628246218211783268674413577194832566319559839241951442752249377514887892896718357669687222457551797191010482441591121076552568073900719867782620569127310781939512593416499837581255494573055963745631658762345516592548382955856960600253309690125258211409674395006129674966840882175891987277917478924774179275142845476374900050300150632723047724672459598935608125907583252345950172906137976013202772035921535331394951639332012514202641345665376855494107786249059220677224830000215005635888203584973658555491779352651904938034216145122442522505492536807384955851181994290175203013928265261122356174874691518733873031146103343360258138949381498186055404267214555207288729159469843797778246199015762293494928298600951583354176275099745121912848896630588411336602382407221710490146990198949454302889548918457771743470876550343705243492107736805705866376840006656481157801732254151644835050890233621099896699976532476606389988477579892296832569388010666682716700693549605199787924982172577354143393242639897737783149476497160041911599199461451198442004918827415071501521904956756846081096118703596423981072405902788335951434581507059551198415545704559688288226755156965441211828653528512033893578765216599377151332187867483753693497690289638722732193896570805108817782168885094743319688319007001911569309099280882446213079417528608781209045374293070720380269443357418152331247912158602298983649732260677841985304571845200283799361307041185568332621761028167900393644714774756271109667356347577849517488708762328825614349259186129991595764177985540865162313100656311272579060339843558622903262007543906426277449367315969728585081251881551081587198542856630300598174680879562709014298605329823371502483514523763337099322788607999296730424324734427107697920993002948794977686216292430025484390827975772528993660)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1901698369407083391372673166849,77100497796108037216498384104569220610,3464772799408200205261029632127308905291141641938155430884648671981059,85079273245348761317871070309357366788,85080409565416877609771543265702489605,340173277405335086275855727462632773262214625631765071476075576488653035974150,209388686248229964216101941574271298838280875374192740565315825212534161153879572287893003,3367314185648776187850554519053,28383000808003759968442144708615427601783325009260157399935264521231412750,301058836456188620181384719,3050430545678850488929169845777,51628377710592321761291069271008315374102113503277312770485782,85080409377202842645930999019253575198,26043228021892487421968038851882541,696973394109864600422990007352034413653552,3763488851832612033385630969393,10142403234178928956058094315941470,10142323978210678118726260724510304,1434201153011340786953261600375936695837804643294669660778583446202388938911142612112075009702,30505942512520507894598563736072003,51629088884306447090295399539645099597951206078862460433379144,588077058089870051169119714449497123008334,301058541290275639657803602,51628990804591831807289163699513133438121452865407647848247234,25962603507745050016952017342148547,165506330457177641579229992759609929672,15254214270175963456093280316829643,85080734083981415483323042964798681045,6302292201000039277501351472760071671184888743067515269117,28383000808003759968442144708615427599124300931958057750477210665386913791]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 22413615977930762301173339861121464568298549011456996102508140801301416257871420965931986503639913366397017149921653997669427565773030673495185719831339943979361813830950848623609992912820738587352482775216570747231264768225763257526078326318486447468375869245824800997987733421073471939231181176066178119384541017980876922455141972426484376499440921165521005209411032008045591183326655786216198193889706222427954983430525573132345864257654654891576869146677008518011841275912801122403752318346047643578384888525070855687416014060756897129220866892129908501886011895033903981811082790118016281312555353367487813715102708279010579860984520678661915644093371646593272145149044323097158039975864438763067732132511530299610177721400360795877909340287248735009554111825705198761086542551991512340766568720284174645700984075330982726763700543286161983504447981589510617018032596076351845931132765915014289950090777496936139219155606636849759525393533988823014269449057326175098774717972807748476353685831467895049846325891302094486516495163978060285771596120803577038696192098907800115493962204509417074934750670898820394957069763993363638841183022428639197742067808035529895215984091240635009413468755745019188832020762667633939938371564681824399308397590613201981898247909675129445666377028474777569260865484599848992003333094756974915626807384349618707101414345156631270859839424560013571000553034781715698739853576193992194087265548543250168267589627827998643624810610660299144506763828264188141490975968005574682352953289930159527707289937872854895800231622261224701144088252735828892203762642797377117508373259915559942371726143299994026870394839249449317802177337288188759306436473709445021466513774317592757286152940379525464756946821281170222191247811110015651508817770487095336545153493283169046874931357271723204962103875716370057357892522209554766345223685198562729468719057404410457621802141559370881232187848885978539550529172919814563099499153779242542518524668933902470921027711319453604529377911987705698209286509764666075330230177438994286714203021995585446324976229946116006757688891040825358654132113951612085671908536473692114825260951859659502563988370253709157766002760910915779322787592190461133715633095157249340483639219719132147838599352138058110121343991223433874659558707669992652767376991800124771856803820772696716817668424669776685641194615519936722890580738811063847142766165893262343306329962892527503851733084379270367690261588062982033401629939686341121800945387686146311862970884132820035414495606651489119125698252853567203838298014856743676032963808634353737850025612496520844489149976304652416123657622301095186084202763558326568769083363704418437654479492635485842022965996696317268603396447800603149333220967086980384392699767223105212584715986971561933678130266423625556335179617627442341930040276861343085310386294811856598275837556287211359031565206666122794202)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [308312833212951669333340160,290413231791265025095642552986808759340881746621046773787523787675588920913935,377257298719252171663320791743324690230834235120277196817116975681523768143895,305895129976396709213679640,212686865157380271538707378892490715161,51628377773450776565955239419409661406644424997130069073113114,36602375933722696134689,6302292201000039277509327408691780970933271621893619101731,34535655960184314310692,6302310171625420832586843291980330633115373490620645945383,51628500406018754722854497004400406759042943379036203749126185,28383000808003759968442144708615427601783974046388028058663906744499515434,1904776274189510116464673575985894900068805368113241456452924621280330974942900272,6302367049981213082237858825898559791604314672519489957938,310730390442896875689914421,6302292201000039277509327408721491531433398890722168844342,769331183504126181747699428787652145053444899301929016,6302382017950231763119964715541716944581329506551748538425,1904750941136214439210828181118795282545457410096781216137524235793524133713817658,1812561849104189969186604658755,6302382007352917612109110396346356228240727527186701758532,19064343255906102722836430788886898063785884386247469341122536511916784726800622301280,2545511824383725878373986644072,6302322144247012275083208944491674192308026574545251381354,588077058089850242918679794960739932811372,422944692818431650387762738239130687587233705038048851136259469421,422943688334938625027275314672625348653953601884043047309984313457,51628377776446855190108875642870875073830751157387025546915954,6302379015660493276110650991369195134134217276183891325059,51629088965133335202486396491374093796280437214883892751151256,51629088923230987401666577281843564792924481012928618945753274,28383230033379251339168312726908776944541399228455447696506067000004882759,51628623005672621308244850272534845967523219994501735712731464,10385831735697826784412456428417357,51628377710592321761291069271008572866839210591917127878062422,2436553755900015493228981956951,22068380863840977312006823049834840,6302292201000039277501351229371163680034083322005851746651,51628868204948562625399819350399587531648191525156558829171040,232513542619166801661478049452977582794007004792679193121203431634204381819259,842229881228037745122286827515252290956846869610406617576089611657376682694389057435767193966369367536002,19064343255906102722836430788886898066711430234449934761064745444665667677878539661701,422941679785078736492472710395379944967598026320880020422544241030,2971186667128732985179490136533,6302352075799385086108376304397364685742869317766515962326,422940675326168498971573310238205086737702236274026274781964710359,6302379014197564358419934888874359522964522357781337387484,51629088944181246569973815293585042535177061554041289736368605,3109815400085126236027799712222,6302379014197564358419933915199850259283847428773864288736,422939670205172299868496428558460289107971692452323807131754476002,3644650234838872595242509939172,3644650234838872560057064108518,149212574642645780515300689548505977177144387923215317469833928019603228218595713374302699,422942884865916494801252844315734229481415361522640610767825285631]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4541004001488482098613639183512272567651875812773963896868390361108121851096581106179096892754508704154249988141283774884206795155420058160810143404882919100727777444865723450518955680083291764190854601634852266682479529264801387157213639088596699817227111456079437608179737383364635856683630162704711689046787074909510731434462407342534539265522278898656528453785624721727521674118939173801940724039874914915227599418176526956422654176848107894259882017452880184789900363236923975604352948572235741660466589845842821088774332842599999503852300306914361442425202881236587277379261216656722446637469011147645191503264751111629334663450950019261341220789224458373894758624794325268032749097529453626462787388018088837207516011757433611808708789897308996944828381965886465242308831875282075205905083743210262460576384485366794781483870773814775221289031288517094046438985264045513427062994699909827927646314858244838621688685767184827644198321929685715969464811368409828213663925516248457476360436411281528421020815764952898323367033975862813366741948772085873579836042859628428944614972270794453782212706719698650470463418598041425351509694616931808864261801211520269167728331441145593443794510025867561345196224063763906783776677402598314571106065097866690953015884074468701183521906239620965471465817220192463463579089737800425331218586106306245840328553845824925452314442809755571460746922820043399603842850760352797318653697360821600261005368288350209835932933095258542113548907053329873587652110084879189892582242358628739132940457954950120928861233394079375031196619462623843397458056635014972848329871468261812268112315444652228740135301132117650913669165768264366575247588633413262234432794516474289694469061405919252221547686082269208122157147902613749224714073545093179582502115612661166740954987681136844723493835763359531772799329878446365688501667633216932595430232922505547738607390980559837670273672955737591986980736344406738862588980296847219807002391457124890409684601630289460859377613581120571459745220255511678414933190948377803501756483791243426698202743799011953600011369386489228204868049932848670613295881360949611451037977378512377160938290014230764524176840401341211470360261425954681618214373458835221722820705370572910272227293258529826177871992747908070675744182656820223390699108650588085582035401644819492488143582499811196945361622065357736862584780864429631618156651318527612460161087993606816525563154873178143495520889318775856981575281198732185386718696517887640830837808554253810608512604206260613538921219607700038227758523162113570109983120250810228868968579921729908732480799390523382216741213856754038669045524696738498799376158877934210010546370783892677763469840118393111057917836352054576761544285097824847786669434508686402520226500709851578297182201047957172938723408414134586222418462516026831196849272868583292976077757966643964995128233744438642224715259139607865354718069755483061251033818782454833878712569935780813322690089421804005191550939691414548289492633087012867397026862750)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6302292201000039277501351067062337815258668664279085625857,51628990822562457322719499114835647746698074904391177802789379,51628990822564284511976595522912126334239026075242808802193924,422939670205172299868897934557420345263626856777718877804004028937,159656362607251300000563716759589214819253965439573798440470764825235369565062354753237525,1272149491666300455630629935343632341795548090330329626,15879459185294083261562702769874759899877093917,276875449727126210991501854,28383270479881873018809010340637972015231626752094867280168064142695379493,46493628113759558443641038211130166125219289008730209902419848670408520234,232516304045699780350939591496706681030802990506439711778187756807285250634286,769324241371305297832966638732686247030402263459213873,308310325320554326405722674,2416716484893934514337261466163,232516414473641328999960190451338708206047243920863820852516927327692704363068,442485446296811936375321149,51629113446152796609000436744332612750304633389133583351198270,422939670205172299868496439468100281813839378573869751884896973441,28383337896205996949264693000671891583624245504220058809488375392194966147,51628990822562457322605160251622697489190842186008858323235460,3464721778320771480522722742750906690076592993518257082057181388780165,304672625551501635699552902,6302367044865957427802948802475878692893236168439805424264,37192095212952838648458,769322779825169928355193068908535739788254069243949707,299841940706200689240060557,51628868204948562625399818685623211505609570182169151560659598,297423793991242603572081296,3464721782740194408182172316233814622094695346243768956654307849450137,3464741532411204035959571088126867116780255365841517604452384042824348,51628377773450776565955239419409661411480570997446354801177246,189001529928557537797567293327473276732433191133161699136584649076068982679995687595750054,2337507670653596717378963681959,28383270460133407531497445658789684036469691655229902588675013198338241195,85080734004695224972547160525899838126,3050424504739119251528302047922,2832481768008691151386056274612,769322778442387607117675559160943387078738650221425334,2379065194834043085583503794067938087851212095643884329381781929713323037076271803,3464741531808479651758420530457196536367073356462839391102670579610301,127825671862582220275835735734470457594841954304402489508572324408496786769213307281519316,276876482798848541182440149,3464769509805156351578120511752606066904892194016294948213747506131674,6302292201000039277501351472760080136174383239496237232859,37635519740046482911964,6302319152918803731445222185927595413014965063186304643806,249917580774117165003100735619352638176,422939670720108761628305386668653192664593044754539956419576640225,6302379023333376872099885316310351464373680859534274769635,118395950399195983826317429840086650120174567568105,769322778442387607116864143928508034089179754284200682,6302382007352917612109110396346356229422364117161840390892,71786750255154611412483564758382326510,422944692671279144620117498648389182922066201843349322768831656687,3464757985849544868824491500906991449142566827570135988645650639532791,3464771149885390422296453470203039977157246162510622655994641116836848,28383405286195619155897435968461132615871813812144662144297430029771224063]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 135927480623679329296129631721133541058108286770721080818703873125641799192090842460127192361887065946329284943638309010804872828080144245302471186010024653226787183272618941640850917267352451454974276194920125938101094837180821682908303216641734247008624197275566105801665940830525583095303891401093458578819993398313224950606345646289633237444428238115633024494099324767189309932094594154439595080452161499568816825131746505100431783749073205155467187364174054902058324827681911145663957445419670560291526108883392836574324119114745223675686292866878532869620939315227612054885440996578822233222010723284491201988209711554072073650231102205619818767853013927331108888741482747019176051579459272101618327070623889036460207551323075754481260708305936430570394554049225838253963070460551885278896496857397639309708618014226270532373152556994214533398231297971525662902161914654467748802337687526872900055259795685711410986548258566215737181327318982129601367160172601232297617506415096587417607111114037400437228338648030895437503759709526615426475819593097995560198359184698541280629220324221438132297633529423888715417692182896280180977763981338869985926290734260851457056085403039989753782489689351798987236406244485326318122487804597521420918014160095118005178485472927158136128577898407431984909667940607315584316002417065094547779365586507131515472384285313255723652029420158092981875930676226112589927879301215029846271271921096292080881245613362261443799995253759473431454574092046669402349282232550122189202076714784795499126908879335470402374192525968640231686423638051767429249154514720035410349991705437296024934302901274538528051786279325292383439147615952658956157820317300034106697439185059803507377598689687953987841974017469921989475814148718086344940251010152854154708356897206195801466536694791421396169827811868927903990891957888386887234912273659954117853186439154403951839854775028037567697490603079940890688967291531304563222101299596597589247009965666086789924979454325548521534908590297962504270919559710137335638068445081649167044900016407594832618258361269294809238160695792478425744724667800521066395486865658745792947637210879933727142641710260248536809794510984530515023589648620117753770213770222188751301102202613935841732225959435462731820901864467669042726331243325079865253693303736710285346600015908626293270595496930360599067687479642763673461310610443979415927444913573908709947476711691663200054852270261204789398525571804830672039445783950675347993302729429802552683236216898837802564940153232611033115228962285727068880848573594758052716343266847873615044408888441482896181012549922882864241611685405942126697899368430910315403328357483809681403524105676531350327484145191475142315468031228970310992225331413288514071690329727766518164035573927097872634399193534984572049853969916346607718519586284999271818488044895146169396619984285154865716006458672815701932029762966896279918932708151651357526467248095461503093573363940744133703155164248551630543590619789629116343595436052)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6302382007352917612109110396346356228241556204911300719621,422944090069449690505595024274446991777246978013795192549261358087,6302382007352917612109111370020899348338812678597919552576,310731423460564987855549506,2297896008576269410524477961286,46051916347564962361245213835855075623120734982203518844262734360965067860,68697714047903646891481162340115259156244784034903,2545511825121595661113846445144,422940675326105639420508678939550281379382259828200213044801221724,217629966953473944232965214,25680714168521618994272,232513542619166801661478049452977582859355843264848170657955018803030930895969,6302322144247146128555060964845662145343605934888909714530,6302292201000039277501351067062337816882846833893981303907,6302379024064127756103539151628455897767069589207980094564,34805823226624287072301441459663973,6302292201000039277501351067062337815258560547097676624998,4449958886924629096,422944692671243226755878448932424310403068991638294970199281251648,12283204842964042893615771670202981482921148896594667984020320471596834351028760148330745565263176,422944692671216286165312894365278335732429752830618827929297532268,422944692671240233600703617539719888117035735108077352807032075635,422944692671216286165312894365278335940419397237195200759457920489,3464762922363143332524879080782045646288631434440011845453686767007213,575683305448853251679497723533984043935333083104056470082194605255253019594818276301090101888228470339059,2592647119151227183519991574668574517006996499182495413727819180170002260171165306747721314175531137877691656543398802943]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 42710412958602114598063576607904876742423879196860362698105858352189233539153438028053627277392770177728482016955005924317946360155914779088093337550110011225701225500350257848067813985144451286881963088093172270381922832612699524709981174365678330568810009511517970302699796982841618485696190492055279114020473012611133995207603098860001090201858881841990041708423540231910414366989805173371191552759682494686584586407627879228405760699284447934207288618401797181061851064585170378514096190088590150922640198740088105404475668492986934215476108332576465120143994098901347112198442364383291676173826435723364824864818605698948592475224279869151776287995901139299586568490999888740021921118596401885752363402954717765940143945590875890290437284395347371416904955234611715775416700551684869340987869809196379022788736220954952500862725935425765461050330529309197474907253438114776768896454076321482132773853912089553666801218719284174672494490843050120426619073213416447881397355219493796265105650704537061615458569573535303680886009478921495793848307637235224321916827124189197741988898971299434151664295281282971894661071123931914850340554831354451687528724904753718083558285640298272261029591696950448925788577681281802712789200130197630455971925348608002752711239126281028449089978822700577305569329358879278401478491636138607981954729815214003682742638332153530955938743608845277206231238744610068593022327384588771748177254851389370227878137947061985666389829969847848409335318626216201959386184367727274554477085726262252095527067886495834729014401244134055372802419496323357112608037518437370997212822729863861599101464409322854982609774865892683884740827543621749029294258167879387992077329411363614031686508592293485816482107366637852431898749852313922186661581513845867023580218251494571110584787031511682982396440187157702515602840175480404633539008175024954715920016043231915176122608181233151928236699612185081764261646780537467200955297149048758117588495338407352617504860053940656596020376925109228138998777016945054730885255052099844953113584298326161994931342366867464542274549026345477466432800978455007046616630029749101628605191826384514283524401283168403630994440161191823513115978947495056653578208502420880657240060825937197112109866455939115287101035905131612687645778802903581841013066749986208602996979692625653241331284659488922284306202451127168886087455626956637414837067499734093232536155437386160451669810514481302037789186845534208053308047076638597732611554990677935034947418863230874400155964668103953566802321114630169801870603046818800480743221045050002926037683634080140171695054958675781934085756777900648845555281670540658892864206117918990216569127224576556330383522157529820763043578716346532965202805722620711340935405202367601823259674036604222375761944531952680086040334216802631953970524071409494652225114144893919179157100884180554795787864214282160885697)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302367041576151343663228964288209911174025336378723940002,696973397761173752458366480077894745863843,3464771154907954641788202545166457792625626975101464657504610695952041,232515972546190623548394652917446449068324211572255022046508788468556838123214,422945295272982883286666189933955901824614884559079033893415204651,3464754695844938215420447063703278643020166045294754304561509379258157,28383270479881471284303934096607869274577677261726220374181516027236890414,308312834077754950122190640,1238076657496366618994812565297,3464721779927856665311936202908367217904609833059204449884454904051508,20284826335856732030056890752546613,3464772800412561017821348304350214348261715357021801099425954309519160,6302292208673190498773832936939655933427914219210491213625,232516966653812028304470645611488450301994238285454884795513081192604033791876,422939670205172299869031711801369147135790769770849160915553007557,2287990063768978781201242535878,51628377710592321761291068606394317481644176943256603368306632,276871021986051799087101897,58860408163186518881001862983061885147938766948088912843782090,51629088884306447313395422287595121150132011280602745999374283,310731423892980938812471244,310731423965038532850399181,37192905966452840249294,6302337113678067963631470551911231527706680872116541634511,310731423965091309408532432,310731128745075759459645393,232139881090439204602034130,310731128745075759459645395,1263255766827695813455123735332400299161556,422939670205172299868496434023582248809629098404854022908043802581,3464721778320771480522722832122676178985258879181783611559147990333401,28383000808003759968442145440748974150606295586660696578705201897598138330,422944090069449690505595018820623794924803299460237109416250750942,28383000808003759968442145440748974150605646272216124413546986145007974380,51629064364377793369954364899927047713537125015307513987610610,51628377710592321761291069271008315359587329714265314743826423,51628377710592321761356410131759680770834327796152111079897082,15603949488337648480662350317520065529324458808139988811109300092113002240609669789695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 48092552582154937086451362453658391985351050551595324050839490739505764863019838904263449705873893767904737505710765058025175751074976278513142011694048973114623549459694609058368001215493012207968082655931703813659600396367641953378288570497057110303612706880158072042556684409603772523778183844152703327388808408133971574999387459006067349009916794592558712446707165762336224769056317884320192521568787313412970462958206945671682103694054005392616260413077410824298346134116243859739388720207169183482872159716679072772352500796902166439471978199011138330046208565287216274981527860232877127425697627581024125889490282518301309653693568023937775898550747416254666649101006072326847322599573027789191055479299307739684902635091882000874754874869301801752456788261787679030260229647399049317261451354923469667717268122458897487742263663447278997731266423164567121416701044045465893354853886935424716074781872065337276587068073338041785037522567981617469661042743470203040175024913790823147415652479884675589540408785609129893238997070092844133924193666928195146525848480860680077437047971022939779783553011556930455910691519904945338855886041597394501292237935795016588387250716774248721125701273876679722196251033322983104824422426201394643778694320071281872763052873606053835007201725906232331220866372449946994859682630476605989742159740337319514088092685960315506556640291882485599704144898184477299716191929891179819650513853780867879245510103704051666318096055322184794772877248694176610444294822414031429910051782131000435303880600979287875423789707136881153640013963444794401458762461121300232692733672576747467280246703595101875631362428676373493972632297463419450736877666845652083927574269567966377739183453053357051575022603595927120616376552074045484297657828090972704797485649256576743137903922533667291496316467798359186129765814668139116392833468163202660109446939757586624321539847880927499695069709264294528879168980245745819562165366840019806447504315790616187720995765590243046241629259588554852044702513873869464911497239717279801057854179076275537958553561068285019485805853785602129089365885996132284054183365806695796058590199632485470084971852949798496997021304780505676155500286850626016192379410221093168096395687913975933969261540280781170453765124849108144421593794864025761388813563371107670172229751080495862555149337779382518421777128379283883438775694414102180996280939763140880591156386875082155585260161414687370807977729493733504465858458673832358823612068895541135270980155500466552001002968231138824727097242915859370456443237399322600187043273731332377741056328874160809879380017266224209463702742423112801028953628760203282542597355162244061557428858504635891168702080563280876555473747150374715069365460749679103639335835788688554151323761167069140353155962712649416832597552557624488581621357499889148819325828283532707300885661881054862917632166558147810005860504740)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1328616569487384284585354351132468401584464,28336793219106019391854,35340406017346007363146472737690492994058296790831600154642200134975011183,6302385000508270865798286877512738150436760097017820363254,2060125676673878196547737532919,51628598503705822844434300303943910870503433671746438091422200,305894244352561382026787321,1747770664211842220227429753623220117977599]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 123508668414396208731576690040884740048689308988619980637924055258575038037956692637550691115133895346785354392193763033715567404164548315905991942533589695153764773948087572679578279228013817188150095012961498241903893407107123877055345016216006560170967738200087602975316201428721809336610080205049664643329520017086191450840254719905654762846611469850482401025799569815377232444655409150352984207660823270382154299251833640310517949053489898180261004041339454213806170288994182073760121689242179304788793774688158449992407925155292842974167474486687201710316956546035458161514074784871597712101781550067276031827443479670337912882592722780215240484498292516578247242929072643557576710313853434913111590203416875237247498778014343006689763765273625442637279471389353503727195331986621730070685540190133918267568637584242372960080234325041541641150193946949519538185732406542055430050188890922263637394651117937514749135171637053475059307043428087685798694070292893446376177723466637779709611389140179233872465288964008014443489966549003179909391973125110151659068611160391181918808502279993822828919044099285533056244699914066743903625503892543459053798536224155343716885928067572268161464109264842004169808196822887844927329595978326770335299521758635022478341422686081967582426134234273905276192769772638242650696489426747153523795825904401685587682912922567680833602885796326499083694802741725385518562015867719174847869524734283928082879804977817369848699747177920622225944744268857260023950422798295834667828795707351455693232943340334043349126100356596252678046702945946509693359586729405931714063323426889617406861550282128797537541435581299693847443418624223161743390460191014612447916651914348544067928997417895133644741894637080427902227432418303309295994525725164812840578042248945464481566083629603157339621435277692126434079309887499778997290948274678664339175927250971167933430081767329477167977887648967306044153256371743255685580163842616396874093941130661254432649829175867582448238302650228546237200230080136726694464985817610092759372896070436547211856259436783948689306115441958833487132937068190091269484374265403378782102374129099726321024515757016127819530600806814980000856469073938805581264728208762229015396969243372161055099834824969782138943334795328644471515911778425627521600776792104747112127087245572623271486276427043316964353468272477365732946099523301441232713793150834954041626535339110511384523319243318797755646253027620473907740074974345979495745022129782093632497787175625537686201216269672391094317641249165062064162387906237280771541100435012207055728936525727463034366784116761121608360493747409474676292722445377448870624803957685318549906153018300300832320551792594491929924252552691238691128453015011600022703801918864857184137315419887110039415001853871761)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [422945496262933852325127913994223433239660283145274492497408997893,6302379014197564358419934888874359526949253383631016475142,28383000808003759968442144708704701371280599756881924071780663838131600017,28383378299914451188812752160888172915768887402041083163894140384350321302,463020773835313463494887096948428995948637933088934998170109419798753164479655801681581600726837128664479721070934686,232516635032899184138754065701995912525980720088640473278889613553371031288508,422939670205172299868496428558461262970694991097037454170228275904,36750094003724708788946,51628377710592321761291067939265290880298925690665750909696737,2773092081736095763897082100451,422944090069449690505595024274446991866383496545621030858697128676,51629064364377793369954364899845918075122518333596330477173478,51628377710592321761356410132003069718724458840226538475404007,696965421338087839006106409514704732928755,549939509884731430982042440486895825730294,3464757985849128030038837569983283498501972619517387560910267543370490,769333741131947950696912890178998563017666932591836063,6302304185313732999847662704498170571376333800776354151329,15603823492975172796183791153938014471490404703271842561606056059261571087903643941796,6302379014197564358419934888874359526949253383631016475558,28383135668628398205620018173179092157736880933568118259532026231708367783,151550166658263728358668223344578182058,696978712644440504751394697443645699275696,100622612332069116287258829789308150539514843736078684331201448971576716636905981097899657760449543095,1677068371670753596965449790997839014968249,87772013567547088122355960965970301802846472636755205832216206181913224366173377578539523078626261978,232516193321132989542671669877620637560696549169200033372855956239394401991674,127827432806495733617833490363773035064049493875556465985554982555780198504560282903690239]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 57569754907313576642225062721738426689075821624452857643670717988422264035858101492487487971469335660650898295459016014926845761681141787114340694441515590178793074062988141361843843853360315499502087997862282843588407930493068843083552155107683841226517964417685939632970860335650891906555379997220558079724981541782027333335534067604910764748252120462696337229027070473078263684248262036932891127154419922687885440817980512579884460444955614024552246186754912113147136310549361685000213619924852189587422702972173959083439341879851313099150512723285487358409283333777920567788048883520610601256873538859896925406075978812153325539221127386421990998192521299446981735259551735016634136929515191116987265925555529230575419391906052989685871169318749319391440906817714934853294385283674194736905874162236394328153577506728581775816398920859040813328592938225643163121961707076081392926555986665131278937364154303726855582442941675641250399941659766791235734418325057666380004387035435223881507301885955137114427460030222163943090424822005518073141797016403055620746257690969025155998454136344375551029464356622494371359172644528415891316280406327758883307848594093212376571862313892455718060253211814738467937842565874450094012488605969648819636507125156715260857857056319639287791068661197047775268858468043258620584598545745187854543835872421083365190972103233487142402368099910705347391209339116947700346851912200642053275780838068794036535456909620385261535458246154966875756044624644461696633991963380066294517025176948961809803983453887621203252460456744229220578294357710326386650160408620478403194670894185007000329803856090419343021951384041573537197898305827680514447094147556812407896767778716672737035207107595294142080478369966426192759935936165313691227987195832527816298756063836298457968811433091147912944685009956595575274692576708104702296785037630735703645190837180676520005468431748020962726965362170004786087715321672092213571330303108702935903538806031090746115142445620746683770242998333744770272770462828817335245266496203818750860700481512061430974592359460668132939041170979700187296538387831537254359243150952400311870517501617821313475841380212046312771463727823556779270855784885822597659981991817433008780291825083115937701986087262021250568869628109068521986248420833848743558165911400815598229724436447197634956041504932247542098006788542741988668640615413101078205496947240206268078364467435047795288372791247965653848607813513004597378758735954724699467592614491317982849098512805664335111029533937901498203477171045757240769319777693686213916636515606108434509804149426973949715995777668825339664268748608723996508304837469538008774088778805351698065494706577093403906516326895807464210620401745290645626531255710862995694485342766987699180767933197631833600989411960690714677131807158247689931465996414552089585817994680580431152103219748268276599536864336771981739570409080443388568)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [422945496262933849766563384697702837843992342523089392933338004486,3464721778320771480522722742750906689670647643846524144142651700919447,28383068260532399050460914592456126047693464554348221689091778717790157978,422944491803960753791528386277824461144653992330642337935381511610,422944491803960753791528386277824461213997977343737467396527766975,2476175087612057426159769206208,24989077542822864854470062235631041,3464772800211644707454197764471622606563391421233261835753883648146892,842229881228037745122286827519776744982428329337313199646304068722093261473780515822822037167194410991086,5890280129988138052409014690104350670921577181953169900376548331172365485603030382141328582378318283040505343]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1098675256618099778738983166911882290803893769731584302342210923518344379758967200445587831121560474211049443375145460129658014986061143821137264455046181084507372438342197500460240468323071729690991534829191485523257596021930638616050143008091239569243440651946457481136491466398678869921630521644294385836228181295793202219805934971101423520395844508969084107640252150524577162992955657151009564327941502917469093772827780135204252877602145965678181832434760170562746759846562244973229624422907274344733965217016257114951356716225391367570932735933904144499410846357860556222223869180701437503924030380283932248261105196297546919052172149302310176819485821786141125386076489589374921114070431087124584336365100101951738310030804266349908937302965414871714856977108510123090096217383811444241031984034713782360091091413343231780142053738840765914511562718213710412992015487129740183918306719130796034278594459498912017173701415794983814824413218964409243859035576014528587977089223913992136707733608870845504921259196814908562907210080798992159333868611357613434058693918300247478446636009184716252183366684643172579599031968577885994234892803334041281543117385047151147706653998627055774549088621083638476708444324458952040934328437665833193418286210626250196022734550736334095344260295249309067626461320739915057079228563552593202274652326532986414061641842088633894135221963103477748464163046455929004190361560581514191126290038010215224346120601600132191727795492967605979019358318573592722555065748834170195835254472578386727372600707705301192786273514756900088741654344899870550182923282484456208028566738567055203664400581825696047799656567992407293552417427016833868171376331261714955548179105555464000918522848032811073222059134438034279072227373755859356047046510718978421833899412835545009936277074696810294226619146808603790101815166058013795488477516060854204050791594596885080875055197309810766023297630159896646576482480839108899732046856412584376120005169021005583812023920072559127051479294558383294213750298270576190293219726818101094841822378402364154982698309726168589049350978051551892134782390669493744996374445368068857858096025783499856765010607064274846403811592497094813195796117323813211324682883407976041661610818642691425192376758541314553274148998542760708651652333632875645100204299063701332427572333545662794462107793582726455543806988772216644490366754887047047539563161536102862532294930179054528337499056353337445175651812962801153155300790156877582322829432387970368306223762337066308109158463502181156503014412527934380030485739173777134811483640388782409300309565645667456273200293858076507516337892630349064529195795377617098007265185337704928690753473387315195036230786343194872583502064941220714116179790738788383785435730978651039988133993665052896)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [422945898487903354718347945273850108253793033279825976046531296864,301056327392686045588668003,422945898487909341028117788684763068934046155860851665210766179944,6302292201000039277501351066804830563967996753031132888778,6302379014197564358420599665250385565570596371038284988286,51628377710592321761291067939265280976778611407623551716704127,304677642975817687855710080,22828264234593452797742888233357465948331048899963925147229603844670557828355745824641,18700092864851457797972131938599993117638986607487277540177770836026992005627786346395,28383391816097925106177806805399276409147205372574613539199066308777263011,15603719727881045237458011364501999548625520630684445670593804653395356928404334886850,15603934659713220486417153885734826189606877508869435935792913295373646899269834948589,28383391801285772595252741300081790620705131546049202743246314703441641457,22828997919510748362315535352707482764080620436167689081774853757605268539147056988159]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 861727553057626301426360414735482978838041586160137816493241968235737198417473872654868638642681116440737173674059589766461130467721360702020009108674811994178621955913645040519814954737573116394270943945923725579064460711056519301209792019157902373409507728982722839183957316032144042376116786305409604851102512893774699831706306329793071916176778297936325730782208916272876218818557058735636683739021276994327543802384755524624094429334493095801828480175648327628280353775282254866488328718442979599145364141669437938299893336176348067212859766630229850851286655229645738110375936173698953151032167282270689790602654068890344409633643425586077589596840687188989815208211349437125151562664853468083748325161461265376969405593220646269963591651661171461396598837281254554099735843559229180432012757873864734646793382395402938031274443296713849579820795383042688962144535071284052425548339469729914299446390322975153513696397813723546685345014752013204567338367713825176448045853158476463802742579678845386886105928618029289540917373251879524430502237185518684920152762032776883181648952177918918141529854544971937999762488771652789474132909155581088200554645693827266004475311798678530493894551452145390361277509729531073593389033209897920709529198007662104002138992832585290560113657113036874989000429518251599088030490223360573487678205231042532678121210550141504868214544387412454332032714985620336691331455605871927957032491968483141913584360376618107200344378213720680792140013771183609948755766410585908287760117767515381714679093898595563630659481559793215930112697632667212209343949791258668844973497491674105905727531107555810753868562536176368191300507048987709112248754241397830717555291837605654013089603141911838955420757223546323855530666518400169886068920843744842383280636072197520121085263572313544701169186270507319917870648767513084283389446655123569103164023439570467068151551009282883035065344896905501456945299001606272236314339320395272676278617988646416689988402342060407807768679921175858927131274779219997477125232665981424814873876809491537674865615194260020117589175047395793574646450533527136451090786038521857524572883905019132646974560675612079135526218502333407561618102040176062957188835963117773227851025344271247236813059835165802932124482261184206380717045062236374877093303203242317220904705538456876420600172014661648287582499454646892866053203691569435775609529671905131592545928795372401720858350689894012919618342892586845110693949385921591028240250688224760082334244209655857966724441820841958407015388464900516437209838333835236223682050803227696143480327794914886440470292334629857040641447841043343150925227045755048048818940270747139384937090288307294542202897876754215649394161136943604416381306044949884470316533045484089748424099024503553952925635580)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [295011698492808666714128456,51628377710592321761291067939265241362697206701493369175294031,12549970983939245007619252170093255455279506023120309156351283202214145477375621057935679040929875,6302292201000039277504675110656999235450783265884032221270,3464744821812473294973497154457763423395723305027784455843969884242008,51628377803391830126760067294333011442489675356639872242958425,422939670965308048166847538657815994969433276868385873198878834779,422939670818188476243722208255414680363003595240986917469253025884,6302292201000039277501351066804843869235562229460429455456,232515972465249893048222144631706137524669718177828137593325306729224767553638,28383081748735063904328455121475870892401236681516823278911650662492586094,51628721112328558175304036501149522507446966043642262323642479,3464744821812473294973497154457762758538247328164579569227803407958237,6302292201000039277505339724654871139728975645923953885411,6302292201000039277501351066804830563968068823819310350565,51628377710592321761350965613726379453736838460003571551224038,37340155633507913842919,36750039964923468759272,297430878387744798961615082,372361697308262978403549419,251479742346921315980722412,51629088899283917207832444421106402489000742941478336909983981,2971207226689284083916404310255,422944692769391791617571391982923114758956652595701895818032464114,41525058277018443148908169856278414704860183792936437602773023160416387315,340167645135424327816708210607729344790145154008849557861940292048353098875124,162184639830002964426851069975206478069,6302373031907414634063372140185522988515183061886796316918,6302361057824499981975763297395688544008403020831471714551,769331183504082621616806033730541309522382534709887224,6302379024064127690765336775293337125275563651210222518521,6302367049981213038677727932503502680768783610154897916154,6302361055266470703233109639322692443826000065926482116859,6302292201000262301296196041971182616676519323928020402428,6302379023333376872099885316191494708917422141382256247037,51628745626269073018571583064332902023151365676970378385441022,51628745638241694431586339770257488172763156173991777777500415,3464764572287368789656739492884603712146831024114597892335993093374208,422943688334995496440488772089905067061958597712815928803805380867,34093708813911246160133,10385792145795233564399451903836427,6302364048420798089974051509467131810555090096871833879013,6302292201000039277501351066804830563672848834657640530406,51628377710592321761291067939265171972770503451585999962358247,51628377710592321761291067939265172018711455484372989013180904,51628377710592321761291067939265172018711455484372989013443049,51628377710592321761291067939265172016293603845143730664096234,51628377710592321761291067939265172018716768975370333464052203,51628377710592321761291067939265172018716768903312739426124268,6302292201000039277501351066804830563082300807321806815725,51628377710592321761291067939265172006622197288226695118832110,3464721778320771480522722742761804366935949612603504073233818954514927,38874100146902776022313067739086969152570607937025394020424491328155992560,2015947539010253102590344790629964227335098858202938821261110603893422900084523505,516740059376569289558421614390947323736553043009138748595026870770,3464721778320771480522722742750906689670647643845343462443343597945331,3464721778320771480522722742761804366935949612603504127277014482960884,232513542619166801661478049452977582924705345863742000298037826985534468407797,273225343545100902337456234899581648018913309336170722489302511715892635156982,47377051646148750608432686961412253618296176729138648125779932152677548535,4233134566412855620062589865090640476050149541089303575249762754249208,3464721778320771480522722742750906689670647643846524144149250381300217,12283033731942030796784525120765155095155620573251792520898614376413173417591062145739702437200378,6302292201000039277501351066834556848030158693697647297022,2069125490060475883376072430736828760769023]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 13194192091440907849618698425568980252153708522555150908786532333433784719918452843588813275406871864004937442888813647423770125122074810919797118931891901999300469443156867095320269416335446937325669673355577249532402534785500838264799397019202241153938769518184505781804736307161584393088049845967478023749179291581121621359767878292511610742998176191378151982902451103663869388164933641359006547127298738542457473608413299408129334181690488075046004889297379523743434905427319652421237825698227563225307047612673808234781297738635641862223987893120711934721729190490119962298573888819557742378472103449572398482889927270243364279843822838516694476336596373837045545862044944062595516603090204528559298181488839082226903331243933622336717063059761305805766689050800108794668019923957723545866834824298078355366310923222473456681826159815944464351582726010142292843174134736086631848220071231947556939790804703460105585597691177103774146001322378486626392703756805479285943027461063309592404063559627153230029798249469893500865451915464657622207090141987222852326775921932308947018908082556578651056862006330830192214580189534089064977733019134840077726631445008855714013262018703378689574045142133836607328760028410908794314454567027133985828707280320414952105007586169367891981092039006004722744075030729681031410515256910157421004067985770719598315124801589201061657458361633279214360490793033977864589364685236317341742931466248973088253344657901420374329925103400900767227625973939242886158062020038066080933879332423036770018047710318556029230677673949098355432861855327130366462724614561046552339870261199413342751476262472613307540459552153097874620364334179935719889666593537074646869907009330328782345570439391815190577629739230224117577923926945881239085081428877202521305309934359358879249386729714118647322381789699411713372933291531221500815305384734349468084989625152124476413327319511746500660997118391828157977134247323382626536939802610120602640873081305002559185081013009321624847933414024597426343796893002057322993126036520456132120795286408163199756243236566877614398146446289377224514062686470707519182425728819132592040392442903876001086366917320669844123828690347946214051894409879111423085345110264700071623460635585036691930306862935233802186447082142304925230119429215770285211530586467270651334215350113552407559975234533616526719832528818207345146554595796630104201535878681738243999487205490179252984531727070427813842261915374103831281676685521389825723406806339965301640962209784002875366321706978428201456917854200285943753371521483666917581638535369142741523029796151051276245893336971337526272839378263752460129393394519468414036104745081432869763249987643315870981403141130439914152083386574771417381469208497219332456896759314887010368188640140371816807885337798349223523860775513810188217403757707542337018228820376804089415989811221946913569495773652658087550813699703480314867661990264107150459678273454915704239560028736433986590181994253928700834093773063082850887716983907055919407624048471535404002361740659527116833171156015790600992619759298240521384616002866812908245376790065693493237049136639111071268)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [769322778442387607116864143897074043453124601493864977,33352703069470324992365263049265337892933753581075527500009947527891173916,422943688457634058403350860976995319983674179916752884615410532904,5675491713105414849077275172246192047372715019265629260459784018903606,232516414244468616484646154562309324022626130072394104956994335599720922366521,51628377710592321761356410131597381879925481586863135412994619,769322778442387607116864143897074044011570955287806525,6302292201000039277508662794644333429411127061790435066430,6302376021042211104730757434053281423969765287886121615935,6302292201000039277504675110656978681792415627415454499392,6302304185313733016190521886536383751603235493822705451585,6302292208307815089441107207339179641663601183079364051522,6302292201000039277501351067062337815258560547100360983107,6302292201000039277501351066983109652744296209506816770628,324015290136406672600613445,769322778442387607116864143897075077335483857683890825,318456628403427541174788650918600451297858420220092220777788172092818995397260,769322778442387607117351040607284074673934024505049899,422939670205172299868719501365264133126223703631618055852174132040,15603719709787868686015104459774225780620355750030522341330954423543087378907637367640,12283033731942030796784525120765155095155620573251792520898620357939154449712490212871473698751354,28383054780554445381135216156707117787841342734766589910583955024204022658,1904755467798475286210808133319390901278838864483367005394050169625822406666109843,19064343274002703012258185969841096646125400924971860683107240906071875803259121845214,387902131801581879962811447892183126898385806712839306516882505556933788170688401804250722074717631011146088815150079]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2146357136327136698018908509765704629008830359165950183507817418351251813025167720452908254059829651988890977616130449997151708840689319636261265784334869403838136934065185068606153188442912937872989731466403479622068159840929318997154400998628042313018916754328522341509625347803586801645911945787679908400845704721711378257849147848748177409623378573172311180694695506795990365804420557571430686380976181207667866396403962695464035698197599037826488360015117809886297335460225006144424462783918646346277326805728985776070325258102458482364330023727795367152402273047650859893475149749616533890958180481896082295062523029814416676924363041015418424449408424877659353289774283135465102190267369756456204272133092316213387504682870859371505740795517776010150294226327410926564930191545728822008513446784683924892222990647442837749607874707982782723652448029966440778441760856498679613129180824984779615718144096566564031758839201947625127524111726457415106166876369811466114339112354443205883535637277005383798512544423318784854552077653350372862157676617805902701044377910770699386974964827771254940952879301634423081947805906398825220759706470365560609045601682426755475635900025840120461385095172519885740072320521278951490050429163584948727322045090551343109445577298211827209285108836457566112211440562623787012387530047782961602536187712216893884039921887644572867399718369355338175843694657665072136086987801374043614098405612104488535952663284627460873547950694606037257564420826235940360052639338688809583014853692084699446290188065833207962907078456317577784200442115323772095813983643730934346249253016511792750866870612340319330556888231374907103746558755112519957217128980726087591041530319077597072440612678446289875439344052440460587476796279335357031926991652667565137511948465574755832055931710299108705345631454056278608925537854438653357670135831558654143686292035744468760202851239311267703110144101464390484842749068145385838841665191340905465586558369467141654901505327498907374807028641320984840995959833892756801735349965789261660267540985937156194530444319113791227202606641240244541038519707076033212680766692182635705173274831047517321463160942927175697412950896883611700148013458591281438799308867473992958128169026494845553231242777260172049360606609375607464044822870039528062283898546037528040111589443709646765443139895854945757274794529976993485711915655562735229710635576517821555930450577599935149151546838932826712926514401883186525375823194374035694488921402366964131031101839302747890803430596673312460394094402496573216816624866950181630874290324708626684281644872301859434953913254696037925164444404574753549849856659272181216830497459540316887267155075136179364741054136476514184613510909725260035081195120873737540203722788249476750832421341877325141038212134486783386359899342203383498272496121730109933512395088322464104803151419935586529108706132789616271906283755806576669583804572141229843696076760)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93911471977830518446882830065560796306763601429681]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 178 s26 17408 (Replay.Compact.unpack 178 17408 63091793027717378489203519659355445772254304284614041942875520284989862369943930636236546677837018108369010361929760665435368916285370205126492626319951411651425400132488233138038013888726118900247482496796246638833462562131048737291060338166147894640723268978623106530977325733799036188960101619563717305375952323477941706201428676715614105000875724324540999256842075807176324999667789486096354324539109878512669650464330358559043490711085605998601608017910955009729713966257639757847800175789591860067976743269264896508372708713737475743015636728467089214160626152537940550995218638091578346435308014189577118531328434686182426078303907383679121853559083288870809041723666443815598424349609696835221582000659603845116477764088834817133616962786526670764133758986380723187756806611330201293098670880829087150876972293666109344481342145089534225314734015679710297086275080205774669715071421084938261260618847108999418897298500044005835360319157870890389369)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520680051974843381573370928375466807819126763809372364603392 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17585
  rw [show get s27 17585 = 231584178501592337520680051974843381573370928375466807819126763809372364603392 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520680051974843381573370928375466807819126763809372364603392 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=113 ∨ i=126 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520680051974843381573370928375466807819126763809372364603392 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520680051974843381573370928375466807819126763809372364603392 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520680051974843381573370928375466807819126763809372364603392 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=113 ∨ i.val=126 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
