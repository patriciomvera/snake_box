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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552966797) (leaf 7527046280383705464964)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 44531361882121)))) (.fork (.fork (.fork (leaf 26940249612301) (leaf 44532435656717)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 98416425328771)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 29138736029701)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516339626131)))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 17044108140563)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 31338296188949)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763))))) (.fork (.fork (.fork (.fork (leaf 50031738707987) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 120407194837147))) (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 18143888236557) (leaf 15944730714125)))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165851) (leaf 52228882915343))) (.fork (.fork (leaf 88521357582479) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87045020344130017658339344) (leaf 87046201075363972919820312)))) (.fork (.fork (.fork (leaf 87046201075363972919820304) (leaf 87046201075363972785569808)) (.fork (leaf 88521357631641) (leaf 106113677910173))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 1351717) (leaf 29140078338083)))) (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528894275619)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517145063587) (leaf 125905424130211))))) (.fork (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 8412526040113556504708) (leaf 1368103)))) (.fork (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005875364007)) (.fork (leaf 97318121824421) (.fork (leaf 101716168335525) (leaf 92919941079177)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318121824393) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 129204361732267)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 26941055131661) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964941) (leaf 26941055082509)) (.fork (leaf 59926672416805) (leaf 59926403915789)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 61027123585039)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 62125695688721)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 106114751783057))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 1466419) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133602810945683))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (.fork (leaf 31339638464533) (leaf 64325255864341)) (.fork (leaf 33538661720085) (leaf 64324987297813)))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 65425170161687)) (.fork (leaf 93696104703966975552176150) (leaf 101717107957911)))) (.fork (.fork (.fork (leaf 100617327796375) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 66524279119897)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641436780481776779288)) (.fork (leaf 94300641436780481642561560) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719529)))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 136901614182553) (leaf 67624193450011)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 1548349))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 68723570860077) (leaf 68723570810925)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810909) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472861) (leaf 139100905971869)) (.fork (leaf 1564735) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356244511) (leaf 34638576148527)) (.fork (leaf 34638576082975) (leaf 96114251527134608588390430))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 1581121)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 141300197728441))) (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 141300197630113) (.fork (leaf 7121298999747529801888) (leaf 1613893)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 6912811079))))) (.fork (.fork (.fork (.fork (leaf 4899528711) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 44535120453641) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 5302231115) (leaf 6107537483))))) (.fork (.fork (.fork (.fork (leaf 6107553867) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987)))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (.fork (leaf 42336231399437) (leaf 51132458688525)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 8855446076609906966728)) (.fork (leaf 8855446076609906966672) (leaf 1728595)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 46734814781461)) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (.fork (leaf 121510599237829) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 65426915254343) (leaf 65426780905495))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103972048106303450790821912)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398278219))) (.fork (.fork (leaf 51133398212635) (leaf 52232909905995)) (.fork (leaf 52232909840411) (leaf 50033349713947)))) (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 53332555767885))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 53332690034719) (leaf 53332690001951))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (leaf 106390194929471084095537232)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 63228831621155) (leaf 63229100056611)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 61029808365639) (leaf 56631493189671))) (.fork (.fork (leaf 65428391780423) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 135805324288199)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))) (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 131407411765419) (leaf 1941613))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897071) (leaf 110621361574202983892762670)) (.fork (leaf 132507192058031) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 1974385))) (.fork (.fork (leaf 62129856913489) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419314385))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 136905641320677)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (.fork (leaf 2023543) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 113039213253971785714155574) (leaf 136905775538407))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (.fork (leaf 66528440295481) (leaf 66528440164409)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 141304224653533)))) (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 141304358887647) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 9482770506747171700960) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3195149) (leaf 3244301)) (.fork (leaf 3326221) (leaf 3211535))) (.fork (.fork (leaf 3408145) (leaf 3457297)) (.fork (leaf 3522833) (leaf 3358995))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3227925) (leaf 3277077))) (.fork (.fork (leaf 3326229) (leaf 3326231)) (.fork (leaf 3424537) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3522845) (leaf 3178785)) (.fork (leaf 3211553) (leaf 3277089))))) (.fork (.fork (.fork (.fork (leaf 3359011) (leaf 3195173)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023)))) (.fork (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3178809)) (.fork (leaf 3211577) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3408193))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205))))) (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342673) (leaf 3162451))) (.fork (.fork (leaf 3277139) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359063) (leaf 3211609)) (.fork (leaf 3359067) (leaf 3178845))) (.fork (.fork (leaf 3211615) (leaf 3277151)) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3162467))) (.fork (.fork (leaf 3342691) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (.fork (leaf 3539301) (leaf 3457387)) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3359091) (leaf 3424627))) (.fork (.fork (leaf 3162487) (leaf 3252619)) (.fork (leaf 3277175) (.fork (leaf 3408249) (leaf 3424633)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11677319175)))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 647175))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10201686040) (leaf 10604339230))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14228217940) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 9664323600) (leaf 125353990062096)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 95668115193886) (leaf 98966650126366))))) (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 125354929586206) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 98967723868206) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 12080242740) (leaf 13893009460)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [5, 15, 23] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.upC 22 0 [30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.upC 25 0 [27, 9, 57] (by decide))⟩,⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 0 [30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 28 0 [30, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 38] (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 0 [38, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 0 [50, 56, 16] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [58, 51, 27] (by decide)),(m.upC 59 0 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 2 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 1 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 15 1 (by decide)),(m.bitC 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 1 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 27 0 (by decide))⟩,⟨(m.bitC 27 1 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 30 1 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),(m.bitC 40 0 (by decide))⟩⟩,⟨⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 48 0 (by decide))⟩⟩,⟨⟨(m.bitC 48 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩⟩,⟨⟨(m.bitC 58 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 58 3 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,39464374277,39464439814,43759407111,39464570888,43759800329,151735020720139,46182978195468,81367350284301,81369497767950,327691245096975,362875617185808,433244361363473,362876690927634,362878838411283,433247582588948,433251877556245,59379265671192,332092513292313,340888606314522,464033908625435,393665701318684,464034445496349,464035519238174,367281180872735,376077273894944,27651248162,19596021795,27651706916,23354118181,27649085478,55572729896,57720213545,53959954474,57720410155,62015377452,62015639597,57718050862,62013018159,178140481753137,230917039886386,160547220000819,195734815412276,178140479787061,477242008440886,442056560644152,477244156055609,512428528144442,512430675628091,477242006474812,512426378563645,21208928318,24430153791,24430219328,28725579841,398961164933269543421546563,58794086468,63089053765,55033827398,58794152007,63089119304,63089512521,63086891082,34536232497912903700556,178141555494989,178141553659982,169343313154127,204529832726608,486040249208913,521224621297746,459650894303315,486039175204948,521223547293781,450852653797462,521227842523223,486039173369944,521223545458777,21745864795,25503961181,29798928479,21206896737,59867893859,64162861157,55570829415,408630210234900743977504872,32174977212080062009449,261707661021290,261707122053227,477245766996076,490440443531373,543217001664622,477245765029999,472846644777072,490439904563313,543216462696562,208932176760947,204533593116788,204533591281781,208931639627894,208931637792887,200133397287032,490441517404281,486042931925114,427975384820241810414702715,244119770468476,244119233466493,226525971714174,261713567125631,244119231500416,525629111111809,543221297156226,512434432610435,525628572143748,525630184984709,521231601340550,552018464051335,525629646016648,31947657353,33021399178,31410196619,31409672332,31408623757,33021464718,31947067535,31946543248,31945494673,33020809362,33020285075,33019236500,26577834133,26576785558,22281818263,3664450022650534889795930886296,66311590041,67385331866,65774129307,65773605020,65772556445,67385397406,66311000223,66310475936,66309427361,67384742050,67384217763,67383169188,60941766821,60940718246,56645750951,302267762492004626020765864,274910391472297,266113224183978,266113223659691,266113222611116,274909317206189,274909316681902,274909315633327,257312835670192,257312834621617,257308539654322,547622564827315,547622564303028,547622563254453,556418657849526,556418657325239,556418656276664,538822176313529,538822175264954,538817880297659,266113761120444,266113760596157,266113759547582,261711418069183,261707123101888,547623101763777,547623101239490,547623100190915,560817239724230,543220758712519,543216463745224,274910928015561,274910927491274,274910926442699,270508584964300,270504289997005,560818852565198,556420268658895,556420268134608,560818315170001,560818314645714,379611858025047785011482836,3723878398533908715133967536342,275657520292919820109484247,33946116849130403926234,295012731564574974149791964,394127675786517427570020575,2047355393945470920762701143535250233823464,3367337155829698736959615799529,311907879299243541086212331,23909610725211147210988,2416152814,4026765552,6174249201,10469216498,36780085492,38390698230,40538181880,44833149178,3490025724,4026896638,7248122112,11543089410,37853958404,38390829318,41612054792,45907022090,129756600832267,116561923903756,116561923379469,129757137703182,129756063437071,129756062912784,402469848453393,398071264547090,398071264022803,402469311058196,402469310533909,391704363136410020340699414,391706724319651455163306263,31289353326164871090456,33650536567599693697305,394124871286943072905269530,33945864629959086248219,191337842970908,186939257491741,472847183614238,481643276636447,468448598135072,472846644646177,481642737668386,226526510551331,235322603573540,222127925072165,226525971583270,235322064605479,508035851194664,516831944216873,503637265715498,516832481087787,4110115690790911347499443425581,110874169648,37635807919851809476914,379620269776376397173166388,257527913381994995692802358,276870726549865660946780472,116241502521,19797899952565706490440786109403452,111947714877,111947911487,3060334074553449714211733901632,114094936391,29856974723800339790458176694391112,473913975381508598435877193,494455678061052546466845003,2297839181240535331792960917836,22068380863841420033864592079065421,158197117715687752731464747466059223376,295012731600610359648588114,113021456723,82956423508,116241895765,116243075414,301056917940763964056211800,24989077512599129068293972283920729,2416744296976998214624686018907,2060165574030118826483497963869,251485055297462513474867550,85080409585223917500413821525277938017,278084965896596592349352291,3268312835528038054057002471783,102286266729,113023684970,102284235115,297423793991242605182685549,696981374102803172644007211920283954680179,28042366043830084112757,229723062631056051436032374,229722914912994870753530232,301057360662582140735721850,33057736388562963894651,3773395991840173693419877044605,30551231273664879989120,113021522305,83086161844304760700203810415336296836,478750269027835068952154501,5493041759201970562852146082814963078116706475549038907835,175075265281858910523386454180783903663904088274178125061283454506124323526767923467260358,304682365342124629197099463,484784271504135513069195721,9991256565195364328563728368074853014678147532,7994239118959625117117335782944056857052617253825045271000,38875030319375692167724100704901160254061825338569940208960546264439787995,28558870808275177877519750536892893,1355837164756023428527701664661395724243426,1535532158532876009524369463934031325434340,23446762641284667271572897463931371,21012873488846466820699227309609458,1176138162766888997800771006289238808531446,102285480440,696981374102783342633197795423551758406138,3819501137640591868,680641836530173276994934841201403965641214,128627755303740464926425922056881882380426325987839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2381019041823337484791525350813513046547628169435876523368208269035542294643761158840383304037818471594396443217411999537547197057922984594015845714992808543795408505353574183377419955002818256563744545581482372203715190537332264815911643544618047490934956630694228842901018642778172903238144348103722854027759382527411459874538350483568633205312509718760771346859581685686359668323921299417764835665714720633292200965685382849451721182410411586977446227097603194179087136435624497159229287218249971502264301222897824044012501017965073372814476120989133946835856045531782628814001875396805913523864974293353130956385210686874504587715853657625242069991945711215832862979516997299452179341344613985677528571394889655886592784201378012077409600507609823590003219309330309475009837741103815303213736495820794983958602300258378118198700337782240828123088302455493896976178039471585969803568738162281696704606827176120369773804515395373086720126772914261099366994578588168732590233664949285758969509241372981694746966692959700113932823727532830693632306721501797106773062636690071496958952615022328443253378770171193559465683758328968092858637508526957850989387349381672436259819132945335025477925645449202904940656664558028091163672613294475092069516831419223043480247144526590894611625390566144298155153831107470309377725962606874958499265438246533944807735687311678762058782420359429790516019612349111189448729314760067243089359904082678486947293221804305792578684216573396327123259184753269595674089935220589237757123315094985932766093968732968027713736217610563924087974660051880202728083355330680230407740109335678071273921067658330634510196301494728560036947796840379709261039101063104720009205814214556362215327725182816583615803304536021587607018260480443686105114372265813810527210913131401139903201363034542915697843424742576801379101119615235852472757389833251830782917397430180888607462458649550111415477539835974628804449371326705088129293015859482624793623302505104192521314826758589237536957202956464535651490979552951668101494786652956238294449468746750052036893311021207992783604097675831535100484418755042088732389188194558685474059738005954758200469309847514959785846269425688248131988828236081762889911812906947847658408427414030793362205340102108927036834746264601916768642216930812592945520385736281055457272427477447808185231450585171999732513889286027233420568491220752748590184882982992766193401132649084142262489919641206223021153956969264709740491543915329714007957839038818058933021083140572131568339384786861875335444800220732978787805394024505246277286024226688457231984682255034671436839483179019478058856692879741626937000630233856452074468195622617756768899128324858371536642598686161062318550378784643110068238941128870956199291576135281322354090402122761654563674157779173295781136361605687490286304769133436512799085819195109624945452957647145052814007519669089852696981471403206204627510210972328494297608908815474465143999352962954247926316352889886957846361943853140352889949814648168705805470455091213073750137770194712824928256071669325909971280731146106397867380722957766193312247830179622365422978483605743364693860060238402125284926137347476886889688984049481418206929462169640965419461316200071248157554628416286679796436598678457211603998780273282875597191027045763997111108556063057783529204156083265052492012661351322461492353775431422520682339652332720457738650779877147870711051532463083244489179394449484170439211941977187931750937481689852806028068529859632597173747878550509934356023561416360840357940122576853036391974114513986442743359643891034217970195338135436105279162235615172215907404177476976123560776538160422713389549837197243025996596675513353050709185290602165310698722893558599430708428863709724141238495242495285429984858371939487617582288505981672895324593197324094388749012305201256401043393883255990064910200990068103183924478563888504737425292186489867502142392943210573113989125285322304555819291414795252036443148985204013282075652848085397129244437358984192245918401198523824467998098369708278977973503560406278726483970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [249921312668153555985076168462700843805,101211738911,422939670229683243940499771893041093309457169938338655501212357408,3773396000105323967912179667745,696981373615926277934134157719443315626786,28485177916386449789731,270827868771593333396607780,680625885226316389102213223646157565498149,304677791720802957804573478,466650384209916075448603431,522716255105494647189502198917861308765035,295004909280271238586569640,22473206980309387091223429402203055,75534425230103487293947617273258435862036447604095924597560252,301050571450086497807700925,422939670229683243940499771893041499017070364857445387641396040682,1912191491029575109798852938753556547740317530609271680380760052765187725831836671]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 872637315373777773791237903754177596587672323722394411242722481606260645043680547206853076868088687169523923131755867686740842309776124385398441815154992064267455365333833569143858019903944340411885732723510057496722801687951633258244846897243722121931806348735592572537432517285330830632960190379604684807617543268549024014231778497971262508883806317336465249594554254973284771071352734407632835800723596300212831734920471008919814894401787978204197472171309747596238167790526342240644302832161766312513123900490269948621753494485583790030479529555650492707578637696154481134418770574642262036850649322946237646251593867948278956733117315763066037331040645735912589421777307656410610754021737146868184862966164058910916199260120457246636668843561744577371710380579598960099982793093088000271119215441759350670236104347745750805809815706148582505699896327235675997255524653499155849686016255489173695399682125559717059933822908470812027022860322403660356957117037678030406458130036293775106838603181688671983771129376260706674245107468707271620051501996234313689196814699578691310746921138907538447759975660476516290067507728751409489529914598782794403528872643051893931521521020207499099130959153541298221558254365055557951016256665614583090230203066661526511219292792648706956531709392571454172068971827511116223350364893122132095270089464957449576299156979496356482442989265492460720430911682354947907350666678725198312834636129076531153970777464099274935349422563494343711853879073173591320976703019478801993813469512198996371687782603558428104546857870290828328309870753719931087973954450007544263896927563393376556791521513559265136486516297187142468004743256354902371539612398725072332732892336799672535230339720354906361899595503320914313325543884187974549232988541445297224310177983085518082893226463619971622081123296898304510328295657934149478260130524305341980672718147559694625467652366993590784926832093702566085648666055703033881371713022209278948624631919304984772116895787512347582496437473903119183051085434320627264255840304823236084514891965369018313338346014571833816597485038064821175520354743367884330986540150975410978928321769872743112225536715846749337321785419205385096387808610352768386898105739241309473687597654322381458812564918820508188868782891692973679551901429613796725061880110757880071160609792359598712887018741285439120260741465782684323925931872717256214505125809462729919837769144294741668095563041658168209172766677363811088973672351445759532338953507079512974273163938443497932934886465514103812295599183872226967775219624046936069188626711389769151828398670998706602795220886481734823109528812215134984258957317806214830016876154186024187510161716786176876334205257552987065434842936818495926547704604598767655184222410852009961866134516)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [308304126367774272855938081,2525627403204806843238224008226,113022506026,51628377713584380363830538561162242825954508719130064810579054,27747218134252147840112,680645826567454980598539776853850388829301,2466236504464184582819367490679,470287788290532664729212038,105505985671,1938474340153056681989179226570437772317833,470277161668759962972722316,67797605706495997883648211980384343189,605597306084915603410851750827440041720913733683377063178948187291,680625883360314897316262491129409117263015,232513542632641835668945496346924066188143129792000937880111542395116865361341,301055294375075096216507841,664302963572076130396118206641637491348933,299846663739403247293076934,5493041764317762045005014176304398830533779649685946275298,232513542632641835668945496342538803050813670996203071167541423291857864398313,1399369376019093430720491393756028975093233,141781359945105330914529268165401566963320570156541,258565351122676239493035703804780287487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4066136125140567304653793230638008185879966809918278190746193056355237161665856584993450269609588432901156721444083716938295353905330904922786089213066544287900246681112297472111226960369426382456795750013179765535447061129874529318202374552584148438602863793843061856562307002804466248779967722453293727101357840410897161501852275044400378824013299637394788357954268138687727478585657430964140081611253533162008468897586661068437540068100939401820456176121847883700932664475201465695544426249793828463313176558322441275530708036237419779636422111248171753953701650524424447613666789716781792659839883615491508438068363462326756876102044434155182642439045224952427171959867935000888529082275152314440719868790109002226349429006034679566268542515251485211012279137117616914697841195250471515093684337944065325248469426572343117326999611688038079402888838458930571944485359519328518578664981984101088547171669128885831566766047455125488861868217327388892615941524706455317287562332987745452678513310957293901763154015682836598173889725807144568633603911139899741803300690797582750387527512490090448164000216171163068193222616975712492449641973850868153411133499800606829876297927774440679352307205210428409543752504897204462562200609270299146743014171065190455329001805727650836397279597358659239930225826459846561688502447319819425617363478249022498346361782496926759240416735795270059037667021836125262859012781106355949975421575298681549950080879953946284120744759017407080540052725132977484165985223982654949444931512950429749520007933356082732936384026478126061641880350385929100484018267469204038669737360801464557578260472641654660503145185127310982444458682555150695189740317264924497428081565051350044502763445276750174112785040209093512484116383567752082165676757543105571988432849179618774818374796915545476767884227670699494688218768401647027407571382162152128635191460225086730310704582177254362812993257109544863915836577704229752068732444404813533727160426940864996203024782125773487614698157393554162210165807256327718624201467792427708834061674441405710564269383577502052308161734135514743771789039843415800723636421573470346649615125846025387299178687690403789661040824068099041071977224442429644675351023679768579890180539644389061980491036401163849035436547607006465914313830588895172137405972690913302947467833310174901832882735453226428904655305139334859613917885387715312665176460303734678054124479501296816495397029064917408924430245833386132635799258601878768607077648746442622384891163325303525852975133293245753540362615157435478027588174239290348635164948419663470998223332924051761625240658702698054526196830241409462742787385613016833735544940759678440416693875532462833809645902162198576400043612467622876269176337790547378916246588725043265382687307832637283546013351022092)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [680645826161727554313344698854611398825500,28485214002356463539751,1881890119114936044387171767855,83086648552810605844948581005076338341,233350725533615477018629853,27009186215327559358183,105505789672,3464721778521565134360574131347795959947840432538970074408803065304939,3763492480381354750471275681644,111948765037,94768895854,301056475002715806500067184,3464721778521565134360574131347795959947840432538970146472994172999552,2198841456864400492345567287169,28383324380021317681187000678246650234881817070610094001989347316909643702,28383000809648661580681823284536629173357315727671822663734411178394687433,8578349718664100208940109188325532861507050662060289214546772085925167034759536417772556049848308,41489390532216808555165530550473574856683948807210667997176742788476878081743130271259870091856862901969243740159]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 244789929853568399213397323287027831330479437689408825157134821455675210398730048960932545961034112917545408001526058230140515299865399915380319495978605246622008008652843006168313169473568148959684145132360756381266390880897178499295161830309762292883709266723839513316096008874430181047664495924615189935016096296643130480117665175138592520336078377471277067476702227599584743350691314977269237864544485587212897093355198289785333351172503924140332497011671062764566002252746495354351861438213120516866799252016411799262619891281481643304239331003075845220554273118125112729908601142066928154524438049869085027494958330282891609743389273570099677584467725893727715804498440690521708500661502258697536510280326226205386040757147572409119247727726152163747754700404331287994587790800146698535524414683837859725402686039507403485003527099999789571129474802883820393684897546964225004447995464222127403837054586790913070034159470609353154048763276395504410404531662693480420136131714913470744184376650807508105883196415859219477170098661843535963747532497419993382647843833397277969789560001561414728437699880647931166496574538697922159268021181079207633114518112290522612566688452809151700863764203998653735493440698821361704411196798658730411182552592016052196263168278616606716699615019358652116410823313840623750454457531836038838951283815137764072125323147875422111725072531551724594994075905759993528391244638538533430688530102377085211712913092977019166236541943178823002474920984613946836396945060030749428881302144811865200818056366123186371896691892180157888192591363472179581087651165843771749781348527075685861425034912287632945827487363244317318663254382373696288316298133553587609116830649957137432137351826924217631412798934787039645400645548321883154712957933108917378549286342146550013494545898104665523379668660266206376470742425287478876181766392166684123788675289168115757165447586524654681870121230728961517721501991600318198766416044456314737591987799121867027335928836242968431939089226514442427393543558132646549408684318262257426950735314987479140326981196996641752655386862465741048958435029889421542035030331282170301430809976851265303215519285443919021604180143459281779648621121229615703496971900315025144424299542378490894076818203992297026096040341935115743962977091750677577809620529504450291188352626715380626916934370738120865614967379376601411031336575321496461272110520157494483417963051786185690466974363534039271985346003854134712006913937581971982421685773641443955408478228259779735283479505070933103055786253652594554864612928625790680897946792079848619512936588802327864349358097237018808098462163239950103062667615970357690907102375628060564519381595612405998817831380064391464504876460757491427450486607262861488280730191015001734694205318901292888250357)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3050424501049752422387882793006,3773395998924588214412358719537,111950075954,4129922732009881355041239865395,102284040244,3773381483992414502928971339829,3525797111177821447951515523127,4169529558678970041954773571641,114095003706,51628377713584380363830538561162242825954951440987833839818811,308304126367774272855414846,2079960525695456527984223688767,297430878405763610013014082,2357267557714277038278685792326,2436495720376259463441191573575,2466273982050450724810612578376,308303240906033336071002185,37634654943360616011851,1822452069906183584195434551372,3763492480381408740881655830605,301058836456188620449814615,24989077542822864908519858592585816,70456386216624323759461067773664434268,372358007887384040822151291,115170383996,2436495720376259463445487065213,3367340786149004507199608330366,59818018515166774244110451217749121154,116242421895,1938453072505124126963317885601132298508425,479948568225676996370372771,297423793991242607867566248,479958604479581744309409962,70457359891139638563532955323616925869,116242684079,3773381483992360453135567296688,28558900509164714169720504127625398,308312981777792938081491127,114097166529,276871759909884336914340048,1911609144309427916661356009681,3723878398533908688737902827732,116242880725,1911606725867618993227567110358,233350430349688099058620632,28558900509164714133691705498048730,2436495720376259463445486868701,115169990881,3773381488715303467134850046179,680641837828544599656069614922436250605797,28558900509164714133691707108661519,85080734083956028483959120700346538285,3060318349957280364977865234734,77103986340849304360926141043612719408,3367345621852282965716307155249,93911472059502939049420887542230735305016373319986,301050571432061101766023475,31289353326164871649589,2292419178002394448254877134422637060823355,3109780340941191465814249511228,111947454781,36749337333016075901248,27747218134218052376898,305885979580639835958942019,114094020932,113020541253,241814238730091270764697926,1822468994867658184605565196615,2971186667128732985185127274825,372366714822651027402135882,116241766731,5397335743342004957008384139956039195459459404,105504741709,34831632655246777522511,3050424501049698372594478258514,696981373615926283982748220930853237168468,111949289813,2466271563903663596975080741206,2416744296976998214634350713175,285340734711801393967176025,252695751842387430690396507,680645824944624516937202231289189549873511,301057360662648111433390440,454574999821002989960436075,37192743583977506773357,696981374102783361978372380764608531011951,29938104371886057809117016161917302,114096773495,2436495720376259463439580764536,23909826915584906828154,33649779844097590303100,36601258895891119217022,23909718829193849739648,83086161844304760257265753474571835779,34684040540910610684293,33059484033738884520327,288967363785980987213879689,16772098722737419833344466591986353492928371087,23909772878986988362128,32321614270791040506258,3763492480381300700669818608024,256314707179050564649097625,37191554706249824999835,3773395996563116707419159271836,32026394321216353147294,37486702611429177891232,470287197922664710911760802,3763492480381246595901639006627,459410703171527897864083877,304684728561435151883966886,33060384698677232179624,3773396000105323967916474636713,276872497779647279658539436,422944692818431650386826074271690199077734451805155790755900856749,51628623005671524557487092191146529998804538814130615261501870,51629113404246428964983334461455435535710287342105347076037039,51629113404246429143389296049700420667996033523292239123880368,422945697399953502337621731372335929695480011760310830125607721393,422942885233841153212249627701066554563678364855934729512197462450,51629137993018020695028386420946343257920768015880948601493939,51628524925955447460556864765773603561897734454809888824924596,51628770125240159304171616338531836071764141443802097725643189,51628377803391831108030969649753502243858307369296779183298998,422944692892006404683719542659811728214599430453453509852633930167,51629113404246429143503635577527368816751686578153100863248824,51628770125240159304133500060895178137613440020007657097566649,51628794672112692414793331239333658028022482312896803769850300,391706724409732243803740605,422944692818431650387718142193251497075966046211592174117687040447,30830530399284500837729461193284032,3763492480381408751883483224513,32174472690159508330946,34535655966782998518211,34535655962384952007108,31583672463447323908549,29517529023204852636102,30108185121534821669319,36750039967126250625480,31436639013189729229257,340930363327552033328273866,442485446296811935570008523,336094070185633119124134348,324003335781555780356020685,423142632894712303955417550,285340291935918021595535823,406213243949297436000262608,372364058473490014717516241,257528946796054668970465746,308303240906033340366494163,279289906697023172663089620,1267801729533547841065361480149,3723878398533908715125376588246,3763492480381408787059264887255,3723878398533908730530352503256,3109856503562975099229216086489,30911660032861337989466484223646170,35049271596843900279592537636477403,236630168396478300677392952305434892764,696981374102595161235098419262847787506141,493256788495342665231178206,483583611051007752809290207,493257379079431785848838624,3961560468077506571460467694049,4090253029095270880087980480995,4090296556919147956344774662629,4090301392622498481251604568551,4209143638755366494641562393065,113023031786,105503955435,105504414188,475112864947218479671548398,484794307758040261008234992,109799250417,109798922738,109799184883,51628623005671524557487092191146529998807047571324639760521716,51628623005671524557487092191146529998805866979703922349218293,51628623005671524557487092191146529998802767692393607506270710,51628623005671524557487092191146529998804981535988384290740727,51628623005671524557487092191146529998805276683893563643566584,51628623005671524557487092191146549820355081120689767595809273,51628623005671524557487092191146529998802767692393607506139642,51628623005671524557487092191146529998802767692437591730592251,422941679662461129174934259229872779517264068360735663512100444668,422941679662461132098428188399665956939278532762747026805674646013,51629113434178348051395414889361034957835201954272430412700158,422941679662461129174934259229873266295094556000825838247741921791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1267826738923787246181310860692989972818719953380258839762255441102414160986239037959514712326417700768897252639358914781921762679029965007781342328057135177572131642872769722131833935395856390266172319266437472804205772402620913968084211441135299817718188155860045742251150415653745955231450448282908136630432886251450170788421909713820702265738572911046145162353430021683655010080286534761039306746381853203728063819810986076646821968302913327644100007680778575059625856183522385306915780394809243894528919311127548473944458989596103517940079451967953181259723393485357272451106772607913143549200115826781586827081854415612759058064165951583977502950125095885527920204083469037326079964816201160767450417912601197450954012964950319094941964480677510863639418307143598873621057118316985028702148891188877812740563069834656740015432093211457456753871272133976813001195571115345607191482618995930640045434511127241690627494308947559388228256880371828473191390568860264820310043112492645168692334553344633312157068829569309033546094475672473022973983876787215391817092610404204813933485583432806586042975750434759619337766602723050397067952977084453003232555623298840913058761412109619623191902128388819819423339816891158646667087298130806213028052973878110564800821742417997841492458982097333203190708922778819160976842896024770191309641222333340418191264525634676979831868092574535265039397073847876925390412674955150356429349263128089571716422445204857616912030613205872049049021873175365358323629632282841058553127389457850835205177867391073443643498647532883078697607363065463964098275385970040186705218006466669453344685047444109892877992535709183699078831985739471577536016897575873137232904199564046711555396257403286113070570632064058236849458074563374646474735811899979029515751189517750738622959997240028422889230379697721948665128101636653481753451923860253037955549819721650077402762258103478164142680343064771029813050470054495223867624588222248462627406261585468349500562213777543310893200226708146775354976038278953549496841694307709633778178519458591511709997195128171075052147140725844770979238143054369155618748554535436731032744210294810196722775726327820804528862886585851346982769180029848937150655586301921114659750277000380801077114042069874988613364621113608654022648679170956038621100276767714897009605643773095128185811093018593312940785671417257766730986168631903222199092476511837509686147702947689104466357566195229812884086241223434452956826578845501720693980074109591074025143232575351610586032212709065458033642859808919543621885353547540042698089201275435047252159342959323309202635740259454822896855023962020373452088927001063691262943577786881006273736627687935271796379491033910739868888508902903568723355391020616415485264722977982086456136202314446518172947258303599237558442073987806026119357826143233067369710218326722428024991113706275965370005033298856030702653086035243639232545497163925655283916428937661918055389688098718357012259354804740581970140236959387687834642772407226750341057455348402415955287040688430661278872600407953486441611660564171100156955661969742081284238298723182522970190668800485879182251622508969193545461399905117860902453355158223882047433061180663217956706789446162445726860218131595683493263393114282566408756693316134580317792664628097672794359485068385590667354905821280685966100194239014179250771102287874115075245662981444705673055151305560360926113504243274485201019666127236594460718654060259607580160066157521515226599899416084249253199326891817495293923871029658210412368413138600190604986050378568912093332753266066041083354269481392883676023222699997)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51628623005671524557487092191146529998802767692474975125936640,422944492049255832994324582302076342502634082757280632386740460033,422945295518277962489462353283122513083935343858849581377196038658,422941679662461129174934259229872373750223706926832605030616144387,30255578934535570725380,34682797512225863113221,4863988760683452936,6302292201365414686837400840217840891414603167761790573067,6302292201365414686834076877792436804708906964053568952846,6302292201365414686837400840207921655064665135383326398993,2505885652097600298778958633490,295012731564541987458783764,422940876193385118863996192408028069275208391578385284205022452245,422939670229692228522573723102323270776869019762303807994188962329,51628524925955447460556864765773603573990386851865743129483806,422939670695591826129804353279246874925636099681890278815068232225,308303093296032159240264229,2060145022143449308805405612582,2416735833167861145145346497063,1904774467147267803964112144543203138102207521631108053455405771436968371406936619,127827554238124694510099167166950095104674015421504447347397925362031810923210173396195886,20447046011897116604632826269276720,308312981777792936201656881,3763492480381300689674971224626,3773396000105323926129932507699,37192960029468036307509,167502525477800362327216208234809530936,28383135660400473635421153327521084037562811554134907643302924444581141050,20852614922617408839291871359670844,302267467019816075650636352,2357271183311054189456251099714,2416739461273719753907621894729,27156778182317086841419,20852813059522141571217234651486796,51628377800389540120647780050949441589758086787904045040704081,162184639830051325739460439622682810964,2436525944407211570107343936086,2060145019929785945975989377627,2416739461273719729718365952604,2436488466673677744489534298719,2179001772729533281170834889312,2268139501663296588765872429668,411048357058066173695498854,166173297343346817027320409715485776487,277154422952952319775224271699651992171,77103986340849304360926145442464537213,304682365432396758633716353,3763492480381300674281539541636,10385831797359241744817104956594824,299846662153940440689711753,51628377713585477114604661437321367608802767114546099485317775,36601637270827585772177,51628696595391232663370518261033790927140833207929778155723414,146231631894184049878747856996625685145,4209129124560900398920000543386,305890702469599640033041051,95841589916,3060328028448395935792596392605,307100218566825491315858079,28383162620346939918772489084810468766903557613809731993875263517430815397,317309547632615659758158690172641915485339541842369194,1125473186273193690495435806302118689965776031868656315,51628598500710840168004704664989596638835188617267764876712637,2436553755900015493231129434814,2297837972314715717163786214079,51628377803391830171361557691394267636338670685787243043789506,3464744821812497814902151008679497156948157711188223202120765602699974,37045314008291889781448,2297896001934901052658784934601,295012731672674566862412490,29856974723800044570495395249560267,295010370201160965587344076,37487080986365644446414,3464759633764803591346394341036291451029506061789720122975481832577744,232514868293736730234502687084792871262411443820564157750156676947978692762323,6302361055265801686321671591363461788872640260638642707157,34831632655242214120151,2436495720228595419067758451416,28383270479881270343482625795863496655064731070720938198485336241554758361,3464757987657644503543231011161171574708461009683976179200256711760608,422940876193427023038941744056498642869364245459593222255378078433,696981374102832883206426034821534257519331,696981374102832883207163850541287111138021,3109856503562993133419739552486,252563705030938630862013134181615442663,680641837260320210849177688211651086850794,168822178809387606603971444087015480044,10142403264407387126731452154551021,232514868293736730234502687092100691675841596454199648591821031792866347096814,295009779833293012843764463,85080734113695610434880810926968806130,85080734133492979066594167933251492600,85080734113695610434880810926969330427,285340291485461300493064956,2268172147088005049414071229184,259947093583189105867266818,24339961226686310250395827815455491,3050424501049752422387882269444,3109856503120091105275994413829,6302292201365414686834077121191271284878890083799048559366,2693894148418124077380078541577,2287990063768852693607158782734,4209143638755366494642367699727,301058541308287839143500561,229723062631075845329591058,51629113404246429277308106768711107665965996214043269899131667,28383405259865537590734717928155148946017388498005154690547459828043127574,36602375944750834129688,305895130084535885419649818,422939670229692228522841332044705638254567448381575588333871340315,167500902667128020416826783050263829278,85080734143402544010713867017989528355,3050424501049698372593137064741,168167626213903181131345639724951935784,3050424501049698372587767831337,85080734083981415483268999769270229807,3423140386208717617,188758245887610907264672341348112571188,10323273131373531958878941419881065943535282471914682129211,261155133526676654541413181,222466703393909317098969919,422944692891991436348388739472890856380949292618855268620713761600,298631686324746573507533633,422945697399953502337353953645247027919489553680423531505455110978,276872497761632884370611011,2416716488878863553430177356613,34241282748907394603847,32617663014660034665288,2227012519653604516969650643044061765901129,28484673513235432610634,30506011840789780536712617361972044,295009779797257610433043278,24989127097901136677734560738089807,301058836456188616423283536,577178715886279451109385750502753301633874,24352620850743750105939,276872497851704879334333268,631635859755516942799583184777927449516887,36749337333015270103896,28558900518836120726619945607928665,422939670229692228522350677535389637151609054523315633520154942299,308303093296051953671117660,44214974365898902536844484252674918008472383724382,44214974365894249751705042562472903095274088569697,3050406367162404153156858977123,28383337896205996949264693000716493073355556818825785537457963428128136037,3050387024349290319090063022950,262368634679266714182949735,2466271568626570575564973415272,422945697718706586699875418259400909407272554059172188482365201258,51628990831541923248567201107753133267597985511504443270929260,5709671412662073875523514545575574218505493359,1941294314267947965133415947121,301057360662648111432375154,35049241881443712377145271124761459,282916093842033505268505460,30830500685096632955841576960924533,296215310875440560202357624,295005647204103770776640377,295010370201167567222086522,3464721783543491772849599968720061968646772021842737175509651930127228,696981373615926269470767868599715203160959,227304768017763046341254017,3723878398533872664338930375555,459410703171492704633396101,2416692306525116194132773706630,24989127097901136785827550743796615,168826884992040986871947332487180196752,19959713518990767974763075358464942,27585225986602111447124855753579440,11463966088474562781881613146197393030281894842,6302382007353765078541603861094122313099373388417574804449,3464771149885856357814483013915642328014948683397301944287139408026604,70273907763064634345424956786778436121099733753606621461384426168514244004346750918997728869970516991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 489919509610696238479365086527480374015397865465013353291904178077242189967029090623409715215563022591673368367991939273295365889306524752367701025618408159144580704936401075727762400388022025400971117491335690967263566200767319205831281256363374012033976534920370413559070268898786855598697099953831841636150286026321363426965301176585632336894839898246916002129413656300554844139547254119215018758499719708625810669470464005008653157035692275952297044585215713379702025068475530349749817336094885976397747953625135352739724999943276200272805207985200139776218503717402483985176581775772579621258603479890112075594863356805251657803544434873626491692430100036620290079304151529662496969181836801727403776360083820638423362582648948816110353985122106906871455238207838769855493588340339965636035809407439932843796649788308207887417482236719815556927011548897696488830802985794190220728894048222713588073590880492423196133409770422165396945288656470268982550730725329636607887806439283737134658518789880151767666243613195232855525642246852599047090938502992518131487894984053639583157608355993140284780734532939469609751444624036906790691215593321685256731906994189128492134820916489064417188528813515566389159359211968315076458104492216106908839617648120411673548701528863533701059063306202384343572178292851886156576824093747424378439352941791920767625062965700542498326335572796419340438583355359670558345182286679656535958121880659238773471837143249476350243804301200279426148110111831050946083414945347964160901350800873774578452240327943147742872306705554829771444193898912234325233870395633689972691634695800246571332592800149773519217776713945947958170655934027392985124864911404966030099936802371030902950674328380842976264303835418919646537279077849005840238550069454794810713721721448740696725216668206905438297371725831040570808909986727708434499908424462040841146258865910676516260613094073390456129241770284098955631316618764445102150675339299922869157613751859993064206255625943182014802955576271509656356869003967341246887981486539918165118898860821685762879252452935075449801827277985938097917502889690977448676055792698973209756618595561549484057601431321989869334224305921892310794623433734218394571693144971360664909936163395512686548558350198860986493467559785346844072328943270580666222481005946602495650413259373756624706559565036165815019288401978717495424004520975544795429259689377751178432979758360058899589590248531673798585741259280034235845361910179036062148471993378328254102537804436064679827738696739524831063128951223740483952783523227737147343966012627746077243738904689954916129733940350472965188538857615696068469070951814005885873525982831448081233905749204139713787531275079616126187451777591273382867204476085445565059338760799790310332152634136020181226048208077532862612734031780645865322210526434900009888193527954217208707792067146448735671800310648932163870912314009140274693887403373503043756160596939107268040779086713987367708027919741861963628806835979074700222142167502012183001587198129025184010082278700551288538942915314915500387924156822205022169223977700423103035839233332215059260681565720454124509250745222349615106277248691923806240263925904807708805163186275218613843710064660746791631989535309603616538055876929690226446049175898185391664190425418229568441125268769688391350064943221128864331527930034134461430652132802943029943515817725594928961609093143624573293405179271197664917558506757690464360707124704420411574479636077833673757196460864514684650347542026106661452997724740649846795427276474)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28383270468362135791397790941427035793083601349100170737611814790749396129,6302382007353765078540274633098337397226469695706503748778,162184964348604985494857252019271507115,1260165177169609706096111527340017896493736958324055214,2268149173217337386396398394548,1990830052235756898354532097206,243021246520722781740604600,3109856503120181183866148920507,1822468997524277513190264511678,2297850062753755709945628728512,1911609144309572031850236910786,3723878398533818590357076352200,33797822254624552361179,222468326869541575619484892,20284826335851861729320266833140957,37634654943364911504606,85080734083975374691255843334925360351,422945697399953500875852316314344109735614179444345825506257968352,307093871986212386994330850,227305210955804592599899365,35273525725333334072550,15416473566350498960768513977294056,1911606725867474862646596967661,37192960029470452227312,6302292201365414686840723910197369435128097777529673653496,51628598503703995655062865032654482025454954634607308259630330,29518339688731844582651,33649113238778796219644,37340443892473248226557,6302319151091257607981123526126481604367946552218435886335,422939670229692228522350677535388906935345721491765160423143677184,47815762257045511871745,459410703171512495842434306,276876482798848542256012547,422944291231055125896776652958530941051978452776682615845489646852,297430878387744801109089541,459410703171527889005485320,513811036672437910421019913,233347625940143951204359434,251485055405562098671164683,1267801730861713414372449492236,1238086335987229865071686884621,3723869935610413561351290264847,422939670401352683745189210510423335576431013592485390920669633810,1881896164777159887445000068376,4090256657200985375872209493275,23041778062452503310179474363817244,20608176124192823071773857920720157,10385831800987052239343518724267294,10385831800987052239343518724791583,10142205168611741242949953351458080,83086161774936595842370646887915396385,83086648750910034172654521025814076706,70456386216586847059251190246918004003,59819560017913150879960194246011723046,249922448552422045979533735536020299047,2047375332365407684828060050250197219024168,1023691663359497750948041213714282748484905,15603949491956813944850474899610249321393283838685197636134862255543032802126931074349,696981374102595161235098419262841076456755,422945496459108248794452606537380353518652768151783896344054635829,232516856104530973598608845008893244386630310235450223559105767756736377560375,1881890118967272017599482240312,281713808976379604833344826,24340129601038615233457584094715196,631639182581701491216328069953291956657469,28383337859998869714123257908453636092390509750744075621206534968139226430,28383391799641272472309868214555847583003156801862863909377047335477353794,430393531643407235837730116,297424236695074984881855815,16308968923225959535192349040287051,1350389322679107626046644106750268573064531,3733781915305984529824146791764,296213834703536110908841302,3464721783342624517317592184183746218709882474387063869561360593886553,308304569071606643158719834,680641838234351290371258073467804696747355,1238086333625308026694462643558,1911606725719918924455430036840,2505823989943959364494886542698,24421288964529243791253746905587139,3773388737547332177506926927300,229721881895328943919570373,3763488852275622205095306239434,16958124875201041625426362242768333,422945898463323551629586671193395936634689309665229790934864403945,30911541116865416832086569659440618,2060175245436675758910058405355,3763492480381246611295070232044,227304768017760847317999085,2436525943521749829174854393326,28383337879748340028152963172532764895865157757447465914364462563602111983,631635859755516942799583328910709858901488,32322569069099636366833,3819448340680711667,307088411101351451642338804,307103760629918017554521590,275666374730075200696229367,308312981777786339131891192,17663899846303076964073697593491385225784401402,2139381647728746745968543931900,422944692891991427579066688711834898962931574994576080328797363709,1822452069906255648387078725119]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 22345518981657712223834710930169066669877849732471951206415568534808531659591096636580483293207044473626107097703088011140182323716586032195012010711400918143028360404434189093616183130778199735381447222707182350106609267995604757005148914868244940386342427248531169566795249130628282234199553272066110789537441904377937788871969092874773131193788215834913544743759212883620797715334948555213544763769992291629575557494343785917399990056394771190825433003353764667177663695100645072740480108660278940182993464432143420541133394000373173591371129154063914245643800600730001055282379961027962633001457536231389275532449909414264181178802620601100217158370506956866573048081908800696572408767100459486138112310442725854671676567168380982756550283650328188784782966522233770759298872433600128899430575952427589873671063670863903647599913750151745830286578981087369661369780075926408423051320359316074093926540552598278806107550288551444181504110269599006874557556237463826590379439862162668668933383668543429880508618877626245631675404435024699487760696042357140383399329364251756683500701750652464654409358146098866570933938897513681877831242831472516896064725517174118505269975027060282338007131966417369486450629067935007527996861493805834709708215049194508952644262976801638012425773317778705563216275508701609426813290157407769178483366367972301848658743529865907750573933954342124746252851066489582267468835524910601768940787803081860164014481163335945703481065664732866681058746200533417593507547863724470360228566045877507822028474399541629574833986546821678435823253876109149059369862980307314383657932648223114672926757349760454268508028276534169190891771837019687684082028970886528143596354369940407898371846525644707406398693936847088943176703764599957268118127247802413430565071625107530768864072776621949303341590375337272903360779790675393610143164518172331659347761092542042032859249307017208973453557237556214085959093940381169331199699970162645206780839816522896622424994123486309345815047352315426441667869501021201261277771743607559366981398581673223427707128934979577189076571084809400037805375259179197620097725304431383528887641471389170060745976534905221983358687955286403986555867494285970945602876562874494516924804430599963138314380368393351255251549807480762146949736616816667333137433787372290559779599906722674786591633617143161418291700563796369224402116418648719394020643483953972003354136262605181501850431835291116644149964300131793166915856346705768224813790637325932890652508141779239989167298506449054768793444909943128850710956198879093584326848297059678603267713841520668219434916849689966763058397986172109795956102049963072379595511333932972942424307197312263186768813939326022126948818875389653944586920217969429264002405913112528854756763786341685281173566677527548470276109682322487827028420406223189186004578513160732296265535256463557389713557724610405478075468057592569213382549853281329164361287730190846941279995611942882723564709025248107251150515643894935794160158937847091933349474072672844832585357651688449152303972551359184976352073408874361936428166370656926911642488709685624890320773917150166500003571110496996775446525702748654414139392437495537796275216437015196552491316940443805006317495518408)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28383337896203586493140484256345711868373778198431742606314410659324272129,2297839181240535336186712071682,310730685662861832802672131,85080734143383198392956350007671037449,232516855888783927744944257486132664041237490482288418015407965224725615386126,151133585647605209121988111,3119741889989765757008771227152,1023691663359497749737934586297354733592081,3763492480380958365525756190226,305895130102515090966093332,10324027474848199497684398499397345489719334343210611547672,20040902579736923990031048924274201,459410260377623521054334516,28383000857370302930557446309642286266292865620366004292665874382090313299,3464769506390290398902472191509584246436046124991456364900883656777301,19797969280835569518415182232165975,275668145617477685215927896,3723878398533872686337485446747,3109815400085126236027799543388,295010370147117773816503903,1531978879875403529787858181656093956111339631114031011224989999854591289345953064912821558880,232513542888777787467830777369409587591868644510677071241618157408815241371235,422945697718697605406804778834462280799128012941341163152412679781,233349692191672781339008616,2060165574029938664904874794601,232513542632646774995053369350311090435536089058325574480604890266258511109738,646734919404947560044017433502154494776725368349726615701391810155,640152901175662735875397556771925092756794424887192296247997374060,659898955863517208381257186962613298816587255274795254608180682349,651671433076911178170482341049826546291730402101769870490081861230,673062992322086856718496940423072102856449142199863893514969554543,653316937634232384212637310232383896796656311812260935154786246256,1047147903958981951381700380599721552448366107640501711438342967967760994077659159502782668401,209388686248230868841799108107048094556393040215773442179533590026796371013936374417137267,3031252380973716833151896597033442582015880172052317221359969366684775318940753524,232513542632646774995053369350311090457316818997296820055263804924809009307253,232513542632646774995053369350311090457324795338926248703090288384178754100857,2934918790482452757756146017396136524927623828636585785543273061114467961604578938,430406665797251917004545659,2525685431496448285460955176574,1904750941246642380759477201717751376341889817337053833175454044601935743150136961,32765309057824266591878,233349840089919732853710479,30506011840789780536712618436206224,28383405259866943661523444544646248162848187015287197321445478288472841874,2466273990020326920764349259411,229721881895320133060370071,31732093114755835895448,411052931922660649335398041,4040782583748739252703300099739,162184315222353895374032518914072780446,3549170796561997471,16415341244740042831715561625322480507848957603,37193104116044648717990,304675872178476213652299433,28383000809649264550325190523621089281713215350713345782484003717138259630,28558900509164714169720502517014193,28558900509164714169729298610036403,10142324030199653918863712181591741,232513542632646774995053369350311090337516820129497761705105855120920734211780,37635645818847963881185,3464741531808479639785799162043930227503733489923666265203484420120290,304682955638128525574446819,232513542632653357616227735703774873105455990806343227543660628858746950819570,475120244689819433395429107,36602375751213432479486,36749301304219057397520,3050424501049752415786249101073,422939670229692228522350693872266481605402882436804907057316011798,31436548886215157980953,1862084288445315304944275398429,20122368936631224314107737525559071,257528356446190115055902496,297422760919513692418055970,422945697007496942651223814471892617233943221954524000944758628133,307095643287906451321397031,35126762546024131370792,37339687186570310459177,28485033816619727232810,28485069849815329578795,36750166096499361029932,287751354254497071139168045,499298908349729660140625710,259946208121448173377920815,301054999191141112865398576,3464762924773918233766151846797413462162003862669044359787249157971761,2812717047605735539791866273586,1990840932863155208015122636595,6302292201365414686834077445699916587878351176597882969908,10142205125085246017967721440157493,10142413177600879592782470374498102,10385831787685474004658636735684407,7302192384999163925776390898786104,28383337869873906245545272448434769145116165318905224460486876146259369785,83085918455395565346629861907813146427,28383081740501313497119242760774346554206057412178050777243148215762984765,28383337859994651428197291731730015361573199242565222939863402381651124030,28383000809649264525763350750770462128525957004544734528077842154826964799,37339687182169042689857,3464736594290226136353137232251059638814811489597172131191597336796995,422944692671279144985671324831739629184030359327206383902283702085,10142324030199653918879105344380743,85080734004689179900673186410368114506,28383230020207982825638113429357325162174762416472374750391794285619355474,10884026937243897532069148304969246812118622038,2268149173217337386396398952279,307100217071630416103382872,51628990804592197182698496424999295452548587776282778391715675,232513542632646774995053369350311090370201208453856183347617323592959421259614,4468072241212071776,308312391463996776758845281,34156845569445014835367112732188515,232516966532477459967265154349154759082770733448986960123637537331911868194661,422945898487843480283440898376964271807070887231744830300017303398,307103760557867024076676968,1267801731894731082500184088426,301051014171944261736046444,36602375751213432479597,4209150892753042071183293947758,222468326869541549580263279,270825949643597757915373425,79097828780239495008063209820724010866,168830454805031263854638360808197103476,232515972465251538552730419993764368296532772867410462524465779288253473922935,3723878398533872721526152503161,51629137924164120308034352649591923588081942062206847259418498,14185336058316252497855822717912785026206789916994920559112850927486133470307229006856606246379403,2525657627235740884918936084364,3464730012271481924047771658601904003890708929418160507997866297827214,276868955662447781113241488,1911609144309572031849968476120,3464730012271481912074419450123431317984541458992322100605568523444189,1904772655686734936889521093885554446392016368651650080252790151167348175699091423,51628966284663543328482216514724882753453376763425162695974885,3464743176307940481722390689959573228224252462718397746460047852347370,28383068260532198207725311238302765896083611120020603002905150506000621550,136964037037321874693912197227595967556785974358243596148415401650540640358123431854515839850723760837673626089246882395358490706298033446911]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5428982501432148562016107396748354513846426376261188792964712334570679860667606107645628344662595756888948198606761713532708332292522744991428138749773784936987827257245195563442665499036696438798798831979968168845785745535321604520596826755314450759427679101851944571326824793407442081067825295257939392409558892248752088392636665223569550845470202828926133924322433563920017721107793049437624020915727160269947922167689630784128425323352625759545058443548407236589468078497130829914206106960934545252109091322717250388049762907158162836773014859364033576622486418236001514457955962349879233300269681087281196935849108838646837429527114350555973524124726653189707913302405421438811718090114681994254095769299719611972712429906966256724538123577326575158244483400016223545339381289813235584980959207345186241078373838915494512975413685537470804217445433667950982043410838990606928629321463746475021517170808090100517120190619837121493681630957840482441483957695499316444522100355587434998305868200476014608127119292056102867078708845847164739582650672739458568404580261467973666696626037066512010911633523951691191944726128526198709607033711764200285833017587852841969964658186933512969297819929626949767894123092324434678561256871580365290888357244596440411238932457185629778071142690659371894770103365179880995604086122528882642566150179908404639443854466163338736769938669930476753554764638497882305881305256462004509799790740977146607991824023979946263939824699404415980371451310098275781996098604080949508455945834672395813994833145902884068634098752351660058141970458545284986220392990392391539392991407184141685107428145750529899534985424566898835550759913901306372767147956302145688990607963817742594812324582471784396616191921076236678644820691682086851177648169968121611736967689110861173655062513172777682761104846490393959432323072392765656159248703809522052422404669186515539218858926494665018984817679175410857252304505548423425308792907672907044027666726663444652233710163910482442059690310772254041144323588164215492255526915633891017764923453650574509495697031652114139293574873418014720308303439087276554508517435374560883330221321850973073805677975287273728064458647871576860264404785411896856103642612575459825386452652700161150002616507143331834364988185545809369420702607608017766269588038977501842366424241310024055786978712192376002294120642772027600218043223146376287683155755318524932950170235468842268929805093060327555519468800514756194029657980926685821559757868120365065685126163302594012156955667075116790149639404774878520176274267779143818109651688669614149523342550549315015934866871108912349354657355281303378172552827134850990071305643387374143457770868963439673460367227349381338709079317790448891548516104482441445332268610413948051768097775027678258041678089702670400932702601094110966050056253138885204057545978799328687421956488147623269554062318734073201181196227761027043648031063647147734468760581761598779089652265089793874521354055214538456494268725498423941527886333232116824542749029537035806075195517872570604837547577877546484883533720227880292306595385374933317906309828863872587822636613674188675927963537299047960061976414226520274947084284154757142455103329694231906633620724293152600026521814906221413047123282773767271770977122748296703762954475593363115818153059478501125000535249630544978198902315180439919534155708368034074683986968988524696579745245824553857784570074565994024826253057057011466593141312022432744909666741723178983071315593605006253973440630)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28383324388255067597976687875773838976144819385824122244805075582974337041,232513542632646775196263960769503963395794660153073453719637616784772636778610,3464730012271481912074419450128875835936406114032301847608954367418486,154206675261193696308501428277889605754,295005647204103772118818939,19797929666754311359293723655839868,10884026937243897532080031589239174628882161806,164843095772086630362388716330688979087,1911601890016730553324172910737,259947093583189105867464850,251482546468226288100483220,166173459780896683451999504693614682263,222469359995307095705198744,2297839181240535336194228265117,70455412472758985807693058785398694046,3464730012271481912074419450150657895833520088048335261736727012090020,15603949482005820848045797102098999338189848003094924108278601893219048498135058260142,51628696565448350932037691622370082560543007448897095919378660,2297893584083135722607916261607,232515751676822616403130754278734598031094306310344170877174356866745639543016,28383324388255067597964714157833106573803167048845004108915514247589830897,3464754695844938209427925019838734348905397787751232847966654302691570,28383324396482590997622841165566848186626690559021872694952571845482029300,15603845727770625298960485049742590995829234311105935719593830240377230212361562267896,1904778083441201020463503845518925661607232692989581367886043442706898390374326522,379621155166037741365797115,1904778988066615102618958295879923212331725847208534806422980231867070214227534083,2109692848188682590625582424325,2139382855178826843498389610764,6302292201365414686834076958922086097138973691552231498011,696981373615975810048128034555024592478493,35273525725333334171934,257528946796050267701944608,1911601888835922722440712462626,1219712915817037077956002928684998147580198,1238062155109366094078000537895,3464762923166857497065845436391352790197112861339386208760562995077426,24340010752750362510993420037792051,1938410545323262848902126572510722506498356,51628990804592197182698496424999295419906262246808555170996631,257528356446190116398080408,217632328136838525700481520,299847253368544491636302321,422940474458853099471192812292337488748329305631302161351465935346,8578361952817597879826340153831148120472360567362133991955870870930009993905613473303028703207935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6679190631536127260892707364111458002430068168996832346994208133494437213977419518034863883002551632684143493098937437036325178915688536714456471971301038998082938488070621279668399184716568291538086485470985550242782750465401789906911069997525721964438923517654958845298868051927819932005989065932728493611517843538152480170155366167998420148428570191910942570238441980044974794955809786422280417459573169299882445554636960439481540919982132969968717933025295938644942518897779622791585401084248301324634315717386973639371991086632419704573767577647203491804442547635466684882160302792496926259506562170812232163122984779928554629780269976419845995042794079760177266213183356778964988943799490903442754943683565026054977303946601765584063239541510105711806220194693119383060603553274876183064832003440694416967497885563770601963953361708506823316232026349239693543430303393936095842404561103216577367997986328389907304321688646661249959646810461308636666333550129234752761521303624315002500901269267056348793118710848401186062752278390238275208371495251156530703025212886868686322835185511954313943089141583459653790081794246396291609523320235853152737309683969648521013675743347833710071615273439752119420716330763918962566807511710158914275542405300229688770241737942438387547403885116222724279646960037105649723544330334925976304491827109208599389239022981077389978502539728608106414462919081994076482400930065243192687689806458815465810180480001277181214371534919126766124773854244511819965667629878881793560414714380980390385793004435673755726015189505032885067584418628728980776365585153957692609112681228161538447207111053809724177441377885954597363792279683507675538898862272643288401685312255420644424502638159482342025148454725105810720141699315010439632020226526469782039464040520712637885642892831411351792004439769649837856292627563403966995777672070356772515864787381445160228467318434131471461937382014841592925382696950102847007543687711598709500533843737237149925843624362005583071815586959839926901415269635958572269718559230278103307265828245461371450275486111388536218469769459126157241818893192647464428648113870831720348517340757930749623970868491705227177204880602516468977943098728822264947138097985213441118846094282544901007377715091763910749504220780607253463845707660017935994363781873093431479378986900094589849050791570922079722857729669985698961709666513961509669651954354306416326023226252841793657832360249279388380117968883022322815018238383769143356504226846336234497565022909440319483309545753432553978507825475996762076481932584935815328893544971471650766540598556471638706764307732745372671530407372977325645822129970072298913627574722936087543214242134708039375539300660110149466378262014163487716253284677892152157404560992848239700929763906524303435480919711435523946716240668997860274439986377762789185917504452641941750778451865449114834172033766314643429854332221709766561786478523890211954758890710650154264181241073)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [307103759765284067192120025,51628377713585477159222482729538847205555278029240688174342886,15603942074025434193717034420643422663748291396184728083390703700640177898349256942315,2416739461273719729719708132076,2297839181092961383599183143662,29856974723800339592255804840256239,51628598485739581833926855938281355609361547913738315428700913,28383270468362135791397792768304082456712249034353763991559204905619464949,51628966284663543328482216514724882753453376763425162695975675,2505823989353699598325020271361,232514647329994095190729497585531026680502331949336394600176383342973629670174,769322778486989097513925410024664728298634024777589540,37634672962157171811110,1241493646080764595533048503130544547865385,270830672514492581113635627,2297893587181972508024955380527,307093872112330767941444401,10385831803403281015463050269532980,77104392404992857814493172601720218421,2456291878458515397782695322422,199392961962955412395102782254962549559,307104350853677382781936440,304685908126004227818005305,299847254161309967449891643,20528274684314352480884928457843517,297423793973223811311674175,280497946928776286155481920,297423793991242609478181697,85080734143383199721626390246577939267,29856974723799454148540266781778757,85080734143412216007620714575462933318,153839996592409789435990888386031897912509190677320,3723878398829110663508848812873,299844891680778949317239626,20284846164661863190820631143326539,19797890041791246993900453969011532,2297850062605929531583268168525,2466271569954772120498770584398,308304569089632041884656463,253228318989209752806616308317693289299,279289906697023172663288661,279290349526967332749222742,2287946543324916370087401497436,295009337021345648611599197,3109856503562993133414639051615,166173459780907564964967657078699664228,2495990595001978371718526411622,3773522938349311086921941263208,259947536305046874896704361,18824057038719933631408865756586858,276872497851709278186152811,232516856104524391580379560184724624509900080752270943640093702614896399000429,422939670229692228888350611191477956071079374275673007638281888627,2268149173217463502580470621045,85080734143412216007620734373381940089,1911609144309554017451727430523,2060145019929785963570591343484,85080409565408418376039506800398017407,33832327020622881016240913838121856,2337507670653596796545680417667,205376111140952779758549567686084010890,232516745528293261025146698279286979868094362215743549582843905114072105264016,19960000754931576289883107172819860,2416735833167969238120587764630,31436729082983253713815,3464772795389972263431150014677190535718672187101236794010781980468153,1254941987336976771421323889976928524874348023669033865813527215832505432591808727109084160959,3107085868013392952722861475085382753315968665440014584624611579188053005264425910369015824857933258191215990235034592208,1916589932702281787580811472658743474037713,422940675399761210738192595509587036434032529590279770675420242902,6302292203923354778938796244260036091228887109522880373722,422944491926656180589865359035627641883539658655914997795800916956,316485244110371147276097346959944464815788863792023961332932318479012518240362971360099262646415399908695695308301311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3017073797824181265148030835081724983972297366255504074053461119945522821210875402905571854326531710688599973167534563305983336694759224508471508663478551126836355695693946660892288580131627688661675976379908758511552050085739270071269709010180287062154498700651568367029891413540550626720257049873001083704699444212911078425395152330742816572284855491658905835997258399108691797173825187898677956768608509756446301713083625272666216827108664377553674112264268285917537670163712708096662573401352260529547136043713897167554697577645519990595945471967318850693735237228976383593255820746054214034323776309202497982094280551982537224922208176558495801867366095704649106478327930889917095932390904288725006077364245161543177517985647502576160268854037335710962805489018824862714490071499316719400566025592869937449834405322316096538471132395575391314526433389085391507355241278952981313463787961581280710073686343358470776289693721572128583913431996252147264388141076551061344516798502825734710142175855746695498767451599984435662821426802756138518720793999388279855941923449736552128471884090430284827197099282520779606808809184365436364955167589631803172857663732241196862534264604353540902182112100812629099280481609366459075091722919802390703517557795655243684650042446452435895297480332034512556654037092765426675912720039449719189675461023146282992733320655954710167028301352925701327690424359498190852998619220788406964911524497006740879988003650178577019541930334198431309265705443034531777496987868903929067145304212806756674196688532836834072115789126653813786460416411687811254593410881979462955195307301776726186278226747773688311342232680790684960601872800329863287353789433263586159228443625388132085183576649933361101622116367096769161467816627042342209851764936840480850316751902994156972554049671369072791295492943333916848445176379418868862154037834753030503978894764162809468154227988284966753331165483390548753242467954909564248080742068632177994120990236164492338595869294339153101419283927364858938477680173489929278282737909036925763893200400595220283294284364797643866667626536701583630198155536572544703751448110327796835979469731270055435556198043588524400612733970664394869148955589856859712859769154336576396918935934224759741709084932218144059174112422576342711587800632689026756338219641879890572506591066750626649617781647295270113286989013539657514089752195143564001158660312544924375747146147160724649614985569680106850185434889963092423727475464432269846252402715487898626437015128308981808497227461062612723692348637206987269648210318809755178552650985604757637493276542601406471152186585777667382062014118131921630741893567294003177710215164327504443771893077898748827488908773111139379250505672586569181278291873698885515378012450315384148533701495139149917637039082686456653177240804461507821700509781993057833717228307161459886254569039584604836928453652674780763591443984102601565987490720718785018433672905020503392066636996701904656348991016689648667559131402420170435772036681659588926329327851538861902192933764481836)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [233349840053877738473432076,6302364048420842691464448570733259401240061825832476648489,51628770125234312494702900799693553581655811522927897639035956,51628377713585477114604654790370092292823042991102184601855270,28383418766169957852153665278449535264621146048519106522391669930034734565,168831915267334988127013952228073350632,6302379014197608959910330976465946419962787908894036764138,84491137480373067559033617412157271942681051477505670992443295166301418475878167300857093800910333439]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1226724595342080311737085222473126579481216930562473476345585456768466714103953382967681625822980502166832359039832074655724484750072613119421161431965969290789824874961505411846793832179641159058995377252641810602209728239675198074410573858773587898533922056665543634129204782919732796748373352522491656356502964362185571308972370859035714959694149877437361555603869236642853395497840506772203202406323632435149668494136887696444646365499356059211317253371343637435022222315712534177994910535514110599386729774844315149383741420950732158910754997944969885622046044467781784933151109195702021968617424721950714833505304072009774818312072386269268716307052712964467657330302754538404514636142988615914280750249165537739234451479157698411287675200602045124363426136521661159947152436351224485720984413484939779159569189978290327443335516282544910053082905802498768689712606652862918850753281247925759516669151198304171642821290689160517769787417307955121230578905430040057220976146061497476355174082895266303951971366411465941413281382349173578402896901902630437971028832091331964196780755921120392932618221515436569642138151811475193248974201815449200804184232270099122481548230829396864877280482945389162687194336912951270892244357573347732620743269187173331686089031763614456697030691442120519840435435795823461477645451875120160910682221673348580039886533838243220631838571409358587416883457988807955082302249134994559730324796117036296860069040701028353943364855412442963827237264696637674524172362137386049914370390201701559934528102279973334865446667499994609883879657511521923200085968637788496420596701842197140236460705526997998747537173277685809691634171663386369144834209372567563281437428107708086907748279254088886896423652398597333378543984351277430350313280892002851052642410459422499905568424360978400467579586276201286786201798603628093028163162364736302640484882962795322211201678615792019238166065870259698388399610283530278855896101380815409338065193839704800038360287989865087405103031028287395345899560479355710793160988259168109278316584653445991185378578314717307252340172340751045825860300658602402982563265081251670760979424682314068821194996760945618379442857239616580986112548859626532281595750554431798681366344763768352706232172891975837852139464905406908937005729124860481257847525370542282392611293911337082783367000044553157619837962206882964628712393051789465632877505997750861576954033185304910429142956004559877031487767786704908533908306366773422959487927657562561776631697925860091582718183706960167304967618851962620167938304801353936056352483935191651877069250792612238714667662222937538491287611009473095741882481236778752383306911021218938355379233467766580992779041304158223354084046223472721788584365625392900787919804922217382956)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [236623192436027309347223717750246614631,6302379014197608959910330976465946415978056883043283936875,83086567542028948170751430060726691444,696981374102832873534429055931778861934227,769322778486989097513925390180145479890304145780090786,51628377713585477114544760441331653667749556207508419056674726,3109852876785516261938224768961,769322778486999986549666860210977489442214971178395591,10141987251264666491994461646596044,163510703383652418382148116492952479704,422945897874752473563372739183833201270734850515417002589551863790,422945897874752473563372739185163483951819156275182854906899081213,36963866511375114312031548323364580060013617804356358109571071]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 623718906452238616259830857230772292243560947453719394199538708855516424279676440569330989627397966694323276320157044290580126349260587802981987931459754821544307388969340960079761593749681916217696134779219809252314616977705640447475149683617460031598746590418697412167713238977863618316539932301935079645620294284880333213957082262948252858068157673990750731350431600350943745076961055883923066203525683052555848049589559312268597824259456428825067280504655313923638231910200339748648316339513147570561009303441181212214473921806161811695933722316470541306844506245335834648004366539948138093489413713146855198564931464275385047358991621866120698745803350210449604677611901691185066756679970976547151063162789167144332947754986691114609239709327676210436039568473858635441858104202127291623616693365738239883336350000885569237559348727235512883446808797636116247981281433960001811463732321189687387659837158218499497535024246755667765257287840122649569262034659437360600827445967210449619475305788268960492399704591200246012812916743530722002465015557237360153944315615470727493935843888351168338497290550987208607726427289102185447505294316486421519743249139970984182427773059362125213785677592016985556023282123881299718290538487337927089527530170710504123873814789775502835319487239262142801925142589303911664017833844999604429082800576223997539994081388807623704499520683668213453662451093298279248027938129276481841399304666196482128942040336076409802671574066697154046944783746813347569924134070860877820760434917442113194294084725301715837970984213341406489896594768385807357538590943011104298167991463628867762671503694010620682696140798313609454801812645642909496449000154589713695518480371920212845035236009554160510836857022547502349755920929681561848502742476865479278794389870202416924973571527183495011310186446386234874377510150142666972059195211768300786126759225380214396040576492862752284428394232468366628003249221724604781292025604019725843670773101043608534872093688175056024340340624362216794913364605001024256923931485051485123026170821047295727725660852021339803617298017589854004894026388186666799445566311932360781769174249491179359487956624123177698225038722687748600899338199189030744041906515595564899419915556827754788412113497140501898039914249272028180222899349308413622506895229234703337156503440829367865580903186023238599001889435854592830334056003238767605041101422461733840378520136835265570152177768500449890015223689073701950677906134370919323826678936888629851498841479783252199665801527467519488414459515295337189638870859704505398605090015214349156969325440119255261048849421413115557063500172420873208324672565838598900512579351425590108403924265940127114164141819886319383455971308267053121378807639482938214841216562638145995893314975692926534216238215508247223391809351350867296941425240575160)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [304684728561435147316406304,275661653156333624854226977,34535655960183509002274,167502525477800362327216208232658151460,646734919404947560044017433502154494776725368349834737280042018857,640152901175662735875397556771925092756794424887300417826647582762,659898955863517208381257186962613298816587255274903376186830891051,673062992322086856718496940423072102856449142199972015093619763244,653316937634232384212637310232383896796656311812369056733436454957,37192960029468032149550,282916093842033504995944499,232513542632646774995053369350311090370183928003053914746486121515703402670132,232513542632646774995053369350311090370201208453856183348502839372690198538294,2495990595001978371716375029816,232513542632646774995053369350311090337516820129557190081136820922045465503801,163510703383652418382148109888631777338,36602159508052907960380,3109777922941762106782305298505,28383000809649264525763350750770396781681651436940793616110812521383995473,671417487764765650676341971240514752351518396195690436196650199122,645089414847626354001862464319597144271794622345553158383072454739,653316937634232384212637310232383896796708301673721057699815499860,640152901175662735875397556771925092756846414748652418793026627669,127825671869992913987023972241176947320357190874084680241456091513243857854801852563531863,25560142364285994731664930188848644355028447291964531516056346436013759071759054219352,28383000809649264525763350750770396784340431986678365045777378594737236057,232513542632646774995053369350311447307359596842902056274574382034271664253019,28383000809649264525763350750770396784341405681021270298418959854320494684,2934918790482452757756146017396136524927623828636423367808908565147134670089922653,5500252059768960210340593428402296851912784770649277324076063871215712,3464721778521638736055096527193651951213124592389576572483663420631137,287758586387105632583100516,6302382007352962213599508431267179997348691909850975447141,24339961217017412576773608484186214,3109834742898240070094595467370,310725224795964731848009836,245252951054120384636087392799660189808,3120134565952880216267691673449434938302291743420045647843253386393172843969685617,22828264234593563225684436882378070892562562690884336428167041954381111706482607532150,6302292201365414686834076958922086097139117925488100026488,24340129601038763005572956227250297,310730685590804238764615803,51629113491050126907811220904398453477145707476556365906061772,2515800046545325065184642476493,51629113404235466453807165092598901156262372847391058555054543,28383000809649264525763350750770396784339296003363789509969459419845634513,37488323863312148048338,15603942082169274498901822248662768525173882261837137895637201877381954276619137231318,13738658448896406902313122831221263408764987864,51628524925955447460556864765773603561899652916193554618296793,51628524925955447460556864765773603561897586880857299148515802,51628524925955447460556864765773603569154683573407226430663131,51628524925955447460556864765773603561900243212003913323948508,34683500108955326228957,34683752310534458976734,34093276356190658505183,30256281531265033841120,34093528557769791252961,32322316867520503622114,36749391376205698673123,233349692479940542497466852,301058836402119036642306533,276871169560024179972155878,6302364048420842691464448570733259405224666632144796690919,6302292201365414686838065454225636869960486018670476569064,1238086333625758402057611094505,2971207224918288568648252926442,10385831787681637027841506108287467,28884667045413489910532176971180524,85080734054259980406329507454762232301,2786699488504505028417314676695093720719031395732769970514746988228625537979689454,680641837260637130753822843051913214601711,3464731657776554193689656180254997729402186468309921397884169859017200,28383230031732741685367844907634874534361341661838996159533805161198037495,3763492480380958365525487561208,127827554178819238968909487376644760008170906856872755589386775142168316734767121969719805,232516966316725475590373219698569717379012345727734361632599342428029191629311]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 885604077140704088315276824507646643347297444226350850766201266778437687709304654956950084586425509766351095411606929887829738377707589882151191546610786445112339551811388811949516979345996292935315451807281332228489968801875330353468307316962315646179288635513748658826209856031263932202597006639574936297503165585140010692748957017351128921286488365131394817805368067143732693607818619558867646473957678269497712852311683700858767462526840517090002078413850833120374661265611112685412015870602574304900354327844494587305725121855345363988768151643622805257325653797344500847571258061623449432058175887450572129780283402072833428692578613522120644144247686304336443356101922529612642459839080458827356825269163470685802469960710701574646824030951329767130495311781658690981866476102617908147444233005756941127821688688056539652715944112514005556112328909726104436148165358884068710914175472751325024648715620551869370319417543534608739933595338312817914917166277862419238358426085872789193435783263819414799192081938263001625204534389737745246995358240145105208023223373817947494283860706913603173900944479984206916394934833704662042372207680083395260658289130380543457345488032341771837156428293842919870600252304024174605496351117917086359251272808623794769365876774255816575331022345947536555352438841331858789713165284592988572046305349815057818103955309131211873627850470718969670731027358599222349659254537252455511519377068518525074515911733046933717243783974721681101323842228271022007256195486122401631225647271444954824873897138142181389851385721444248428620720880212016289727781593208460658609395455602425932254472271042598990513311996785109692478435433179255803951011629965103385930455739522045221974328694958299998056845333072420777755326071724437801415359243494116077617115980859218487562470511948015294638855061326860770350252562301021726284097078673618583827993280616917584514035510614220944597731078068358986511214735757621809125960648977910688449754188325969744216524888091502501467069136134312549910961704432302426616186799568488408820274092787331658681214259987816394738767113615667400501795121963951083399384169811606248097953168819808271678322720843525693324854657943944912132227317500341073351722279482128663947907838899179579553240939290288181832890291024385039858720934015172128792164514018157354681588728920522849819778567423713623149613624158196084867688722718431992534635864206439404996708189765479253644307556640112656703136177203844109774222906504165680462557812433913025339060804694193176007022029674045639191132338824857196102703464047562902713647769977341896651395215538871534112294170660738218968573110475490832188367923078655715142589626746915934802361329441867431507044838332990939188153037597415145676790709709654427989261869069056989270659160802541150366251195486481329097731524797150765883546558842617143202297694329859101506736966492919763070903271274103118740205530096032151112912323448421455979351984016731363711905721083868769080417632961018504898911488358071541658558065626828092914241783422375750074197022755493348998744226636697682091900227682866404312757970791694729393458915853957891901336421561316506160588377407657598053871528409163118140194695575314578069822014460755168068068)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422939670229692228522350677536719027406668380872265581430400363017,5174360963117194438887455758878790776087783950,301058541290275639657802368,165506330457177641579229992759609928329,85080734083981415483323042964798679729,3464731657776210893735318443730051758105325036841441583461216357362394,51628377713585477114544760441331653667749556207464434833304285,1822460533715320677872888359646,232513542632646774995053369350311090435536089545143031140826542299099452025568,310731275328139656372562657,6302292201365414686838065454225636867156346613536866609898,36602375933722696133358,51628377713585477114610099308484216251288308750807877429766896,51628524925955447460556864765773603561896553628883239776299763,51628990873446097569697984019631736828237959790998569927060215,51628377713585477114610099308727605162905351337051356921080568,6302361055265801686321671591363461787691814333989594082042,6302382007352962213599507457592639299677272823909713718012,588077058089850242918679794960739932809985,3464762923568592079976552396256448989775864794743132733804960485223170,51628377773451142030583895799011462416442582658570265562458886,6302379014197608959910330976446101896730387174291917777671,22068380863840977312006823049833247,51628377713585477114544758447489719404242158198127291548838691,422943688334941618182628573807649902205799387921706785278314949413,1904750941246642380759477201717748452044937790501332501148300204856150289312525094,310731275328078083720489767,422945496630732772266600904217774397999091696429777000434211498792,3109815400085126236027799710505,422944692818431650387718142193251497075966045030766247468638415659,114019022264943728538062397478023913569333656964591520317803321406902495807773482080883891611351526194,3464721778521638739053367983840464999965704197871226040228713776720693,1938474340558704874062212580944608443411257,15879459185294083261562702769874759899877092155,696981374102783342633197795423546388785980,380875801507919948274864706231620475866978972910022862256489033887849842486081,165507466074028114678064361015297944395,232516303816527062411547537334870130021554441888845475953424319582950180694877,51628500406019120098269275578202283755635994946477625972108127,25557103902333738253865460967058279,422945697007496941189632974168171674659302952486638904317586975599,422939670229692228522885933533108857309079760243977919921337936786,310727585979206165597399955,34677838368054314106808268548696341295884533093690151546923731973739654055,232513542632646774995347644424080931255752482243838941039748964947252168895411,422944692671219279320666148058443474729007726226523634351629151168,284080851911100941162973371872438510394356611855829664780469570915847357344708,28383000809649264525796281672956260590413211679162441995575121421425454028,34677838368054314106808272568271869768147880294761123947451310544650513377,34677838368054314106808268548696341295884533093690151103337169882115746811,11463971512387127833502099439177370402819615743]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 283651048701030116908728434034678442851446019705197590673348592830350083277418207651227967836160311411224220829452270696556900754244952558831448760038375792599911215567698933447054889131480673543090336522146027273288459460887838757837259656440537349814888975991322794716533400798602469673648551418056813454713842694429150000593521702977511479815502029417796816943518758751615642485383899813887767031762090291968009552876142892734403991581652323173132736992063366214657882484170152557659705320791663070278194357161692437780044294489621471513658503078295129920138490260170148005418825506649935313053542014965203350035417086811238690308812772066025171085284890681804351868491384937752817977074648688663630794449176509890395806028733304491323404374810698399242411453974287188125552156700306544431889696926657211865925756030080126681073417333299199130156361682334688315139397248536121721094937958165028306173885188323480374391952674773293997072565507545255590393902183423922369730564324455987174850390733491430617533937406178623527915127772574386578987542439779695234375023205048300412025168666432751603206469964215536872474692348759984985321155386061527200761330197544986063018133914376193952159603671107462596052332621300690202042079609411916013767010277461578338724920940558508258107640773545361441946063971757563311060906002811743804238478565304235319255731758821023954727009937221514894318546166101425820653962513889662790961483772690421785571651085250962510690829965151321962966275809079311757776194910722464342389796833706538585116449183935609935409635940358054859792853290753424207597282963519158670582516002902993471412159549938011181467575549471046238183915663006165644123602594542628700897095404858957453529788831541531791976936458494514198428214272953843330468665891295569710684759235158340037900593322890034103630803749330637362993123943426976105535787494557582060493280775307676134859676393148158801156990881416288810329686148611182028304448627519255173287020102137968588549566649366829847558597256973918554310008538653033809610404362828609599023694548920948554228869267331780567219819017180708546116270301601254225271472852122030549387006747978786318346387170056480370512801772348884649251169878928851390152631855298777030121709446088049507663248957831450523347477805439697933667867732547600946469213086119120355318397742936125460866618486807592586840173913917589703942818294811003095539632247504757017221711096326552295994989431709725818831173164655567443571028014096529577803701152723491771836659546135126081350068516591488054660559773763496513333834598232884951716168688691313661841733589499922838694073799014411729359002299499169030872843115669650360889154906067628371040033819869203453411828879455026478458873460543028267325961656861603526423378705671677784939826487393265708827850559226892854732121080115212340474280457666821058019849274361513519260586754033287649287903759267321147168561599150559018562153055077817169251784643645304694291141955236156958079147704219825500316376776211042789654080431629068823015523466815452428728897843657124005259399059146915537643137)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [442485446296811936375319675,51628377713585477114544758447489481719756387265353894214249979,422944692818431650386826074271690199077734450624329864106852232700,51628990831541923248567201107753133267596804685577794222304766,51628868204948927911595281581488799829840063443866950036631039]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 750040197084121626524012479557556559249796105375707233865253224935868400789472088225965620045897131180636197650313590043223170884554242193510584947951366518045851740478560467290380120399809849104610831613569818720513069072732595923981989754794496396947444750786539718611634769201857713315033212174590636295083996150688117567503751666641527233168358632667573916346834345576978233071096243798425737282071869717892983367097551057543700654580729070270390919932722669580801752869406422328583892171881487080849723574192685452490614337610989253444085592234716554672875953252036273390216173997335370992085160517683893083456507345013573586986808439545759070904710577339223700320764677653004643734183057830997727383993704053230227690288004169451180116078990336705699954807598250972263544482625516389684725682940172458394780841584975271195652049270638169585838200814795609533269175481869719005815993641330006874989129534379399746925652527543736840356970471126563226050877170532564144719606818001419843132642812858915336411161079169395309778724575250733482206702634895109975467498667445058279648939628005505775099934439099504932124092112956179707905736842796426129764701606427126905390569256509059002792321996822239914186116558564050914604401949450882216876547212637953588376933164313035051295270339099569337378363234732654497802691403365352378602842206989023089837798675291443435783512778747590135604998510665678717873531612659086991714927079568386156276570555266106982816419322352018046579300474722136711953109120934898093644444353765833160248137860832553935446636432109137244260110298788897167380670719328809399952016707184642909046186756577659422007590254569430183751434474336696697124617829192440848786454809528740173831169537227057596934097250961348307083582207089259733265282020215941878901079876807978033208932514352165308741167178466083738040873343914488686473245621021412261905636158483315127457653862232738309564741521291817065853929489957843512961520500555530416095976972583472784670924110755654046391508223278991359619881094727705514350970313407548991456854475800659367627223395124037764284135652848579989452129248499615507815880417658572937973630186426108460634098489742024123460118050087895210061735341373818131528490552816998603384059819828578730212980080802575315109598734099218556910511471064305943424567261422732905202137289892409766055386689077517516714412415262650755469766045048537602349533364131601856421140880484226350338342395786663577432251476479889189999163328526504337685511294365092329995759952191639844370614070094466348252006319829569570858004358481114286624256214037822496822984755805437205878601929454739087639246980974370761164718653035847426284964719130748873718633320831600065136894162831658891154467944505897435962424089700108161835337661)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [33507709397909322960942432741174797,232516856104514512326028099828262942027610803681296717527486637754695244230162,6302367041576195945153626025534492982610570633101735898644,6302379014197608959910331950120642594401067654501127958048,3050424504739119251528302046758,6302292201365414686840723910197369435128097777527794445864,51629113404235466453807165092598901152636185918544710359854635,3464762922363118755721157902181293362978712862903665276377618674101887,3464757985848956384550488293078003490191641648835948117189503875296901,51629113404235466453807165092598901142963007501388293664943789,310731423892980920827293359,422945697007496941189588296438570360551199737236053786875206250252,28383405259861319206708079201687702680661428203056010875190151733404544833,83086567591561058623177678062009888579,28383000809649264525763350750770396781681651555803592668557927526745550660,310722420152275189105438533,3464731657776210893733856808206567937344500818766089964688875946520400,6302367041576195945153625051869893283873276819442551238565,85080734083962077393206224299293126568,25560142364285994731664932599550060645435131622746652536001428148247464538386470285227,28383337868228401173284611857072909457792526469654629047860793244837490604,2287990063768978781201242533805,275661653156300639505395709,51628377713585477114544757782875464019047124567511953216319486,310731423965091317998465023]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5195879915612541974575782795475417604981127377348983886238291750341020999860024491757032214643272210453859488916901682549744985907105338456315968040634300634275297153911803738726514486696960038418458326126675908472164442927648212312767635506457486293601893275322936047621647453054438692248012836619714626377176256046634266615106952989124773223628111694159540490694673449776717218082445500953128072376894311177749051132140407442035068338475853798550552388037230554149215896937978943642781063914255695697841743884821818523285350187762435862716860283292919290082159048413048788911952648607342705089985080023361672922695226667808837479030667531402310441677732989831297213598501204956483643381366870039690929901065786372020465639908828035481088681709674858751320137026925147712665747279239689413461940367371852678975005820147507043359821966746135872719637423187291636738477415875239366921955183817908805151269601641955094760626113208670140035080125550345974650102483510304578131305328461637028379322224716061734591662291009881288996931428561852088874079368904571886312232047933845770099369468842470683515955380103085768308059916053629262778889805412742422167118838276528519875501177724812123148624496380981281579521728420101588994894961796636943405661164804910044184807259730985785020459511075156047146794338757904921223133642750775307612210077514180609239608749022367999833183146598403837901772647159073245008307369214562629020024879460113259879254488023875270237742394913287416867083967941475336099524448049383657242563034725936518223466918199209045841847552813032014335390497106942776126297769501352448412897976679517696544148178398734251550581989051353811384358314736777461655162056391201087661788324246736649907779882715655302865833887679811312496442243815424276102485621590296570283414026235187471201804690465518244219978582731406204988416240493311567429982432550276759633066432867083071765637843953219990685935063585549453739419965424411419512965776730574765146265639687555102825246134582440516249438427905164935342565320117421973744747927939936303936718013173273005785079767517001589436914770305053817671140676502131929988142600493374797346134560582901067711557746120558313980859306304250739819928220360284497879089715398462448800546553666451222633848674213756874615116887859374930619327942890665330577491260515964244588363515045514116514323363120807765906106301098037324211551498959904703689846149075251100382963433882947231654909856799980971971546799611910993512086495451819538410331562745239776770175536747823509441136966064932881833299447905243004937230055786959965583254488585281921643612786471065154538048842153294684903911445050942982130846009111972971825393066209464966911687445132571788837535367485045673810729017562440147339617480416959798769430377274296477599012299513683737105976223456817605685142088154751992359085611972998565848306042495923389252351957190375228648704863976884858163138334308814252444037556966520146006295855775427595048)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [304684285785468187633430528,37192905946661630947331,2495990593821332564853233463300,3464757985848956384550488293078003490921848008648665384620401693569123,51628475886090466244042088020235606627641987451916230176551016,653316937634232384212637310232383896796656312993050762642635436319,275660765694750343681978660,51629064364378158745363697625494032346368496309126819558470002,187009140609790469944806906940441107697048332962784578477860115012447767992265331484930419,3464721778521638736055096527193657268693025121402952242788427017499071,51628475886090466244042088020235606624015800523069881981350337,422945295272985876442019410948047112981459192214277807449232912835,310722420656678347371852228,6302292201365414686834076796534051414581734605089743843782,51628377803391830171361557691394257725561111901936595254915527,769331914254906731586135870588373081657611270967538120,232516193590785113766156736842798611549459444298536122808822138408334871769546,769322778486989097513925390180145479890304145780847052,6302307178469130871370096402603744923658085526104775602637,20852773378941108211507261645402574,251482546324095706861842895,372361697308262978403545552,2971207226689284083916404306385,19959802654301111958844889001013714,10142403264407387631141205342040531,340173277405335086476722982995006557704959887174380622157191979952984040452564,2786653348949409573447807236618416126028412611455832396577226142854470716841144789,769331183504088066134676768745956723516101443001266646,6302292201365637710628921771522103824855590078842003534295,769333375756544062489054074273205797940630926900081112,769331914254906731586135870588373081657611270967538137,769322778487016322098256992752123243997102191435592154,3464764572287368789656739537486094109208077307186034437632716105331163,51628377713585477114544761770559718796653246345806091749077469,6302292201365414686834076796355751771851919589571623662046,51628377713585477114544757115746318510173451075841349810368991,51628377713585477114544757115746318553696551469399080512106976,51628377713585477114544757115746318553696551469399078901101025,3464721778521638736055096527204549628478594937918779447456668058923490,232513542632646774995053369350311625713325173420941392618692331031147015877091,4233134566412880139991243719312374210576357484458435882342571540328932,516740059376572282713774868080123804883090445956763003944874881509,3464721778521638736055096527193651951213292969160618836666192702353894,4233134566412880139991243719312374209602583946036241475075717691879911,3464721778521638736055096527193651951213292969161799518372099485708776,28383000809649264525763350750770396785670796044989094450036746180952863209,3486193907448908450642180616683,18580678008860769471511811558912492,3289459086313404640189796502985407265521618735047397395064171062014463]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3739275039267381418194430056409588916790876806506945488219374162438288385829728577757601451847029764235165858167665372521335142674575211802144125116897021485727498797670562080073410107566473737950377236962446948602235845693268921099777745923238345995691339292673142381173429701364926872684628113870781823765940254220328168827063300343541824087288166591119708216320632563437658685348562132498445404484107981752050060282564232099268949418250392487223400419167514605104533901272271478720324417240081812271919313148817098247543256156691464801508893021184542083531346440962201144173272470615234009390774782179218560438977327523853491429511844554101502811777013017865055223368469447130732528820662690035705468910329745474413446037722340608500638014414691556436649501161251580728752283244633500174319074401535829834348167062919219666792181172281340272249392269413636155061646157961253653399908566374144199497713752248244674884195267058499569973654586212294986248069005475650410538686056699218191592115568460006171699711428424333711822002473882728881141201959987052381245902138034741185964263859860351699499886671851878234170357701353343598727580890042258877500563238279148913732173740091250573612700946567406148236126330742222487952375167139087620942518227808178853291918024083529603426340606276856935836591064932080421147574694345591448897716696822158039834219257660542126857796361007916570570843950209724043449433182423546601409436985064426178015909268132359368663478182117983635322455937834856922592702826817987762733259439452162410917533109739683884440673573479512580424638842819123123861880974439868795400582427231038873603938527940598058925694287811679918052895087455346556446491104267126936992338535961803318030196473375384258887065870272527580999956942257204671821169881796583966831248767144257902533414862851917409876318969841796061693939206052230223098177056495450663127630119629547823187791580710508577607246002366828184223701841353948059354453083380634533669974063596284190230805845135530042807079731994354296412323767229742266994229163445780752330289627950694185992112273920602985954588520706704112181928216495313918410274724144036323256103427894980559393456772249010376761303759554366844984687533357060010470395376794360434990100428810381954421385605327935137575656740828782293715466503290101288821069846503742819823338487439536518447192979157302925723859384042448538442887184778615870629635885282077353011389756216983091028229948216100317945356049161940804389765338739024712552315479595775979130940920352617669993475734184756257816149161581934516962527692422442935074761106859845059792106619870622846461564532115791602713083373241664683029062337985120014313120452200955558706296007950820176406746413853701624753506623392198714706786604511853004440422526853960437115504471285332562981465916889712108425546950205729819112626277524622325719071579963082536567370171950291949993966720654283419100884913257378356536101077964027313866552948942252385664657991500485235896968490579651414782692026021488557835984040752635932587642748439190191985041538)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93911471983275036317617845480974790025671892808645]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 454 s17 12800 (Replay.Compact.unpack 454 12800 39339573529187155791601104089079701494037303000466918139519956589333737443780410598243293402626382647780599913335765855130014595803337772765622022716525513652044512655924687497704946361706055473666526167046536783659380256424145180356947172337711035559570447850397114361342252016538287531706899395796974920548218115692446614489922304460604026872781420105127785739251815957962659560313528793410383128091421080983422787695184898702423983968438301513840413221181218840953366731075780211182125000697401938810519400666083985768544995783998214811522282964587864704923992222409684976137743955279239221319909120292628517161251572286498933040322086749084897210632673596147381030838171729759898788587451514177696477670623649828759237541727306667669106865674575938120593480288914906648046220741674595367623414229609051172067744282821194219713474925090689993902864261636565980555499189948173183338231129657993314146491980667940511602130994384896191015323916350786305686262841782656193671901466152490416263234748421567812614911927132450456212220350512246445816269619202432934942322423617335357612526986649629414518287844566207144901209044931591677205930635216322374212610447173746260634563914663163157540826808133087634675764271413632217498253514943895050786881122658968072834340372110909572054690455493524071393914065630233483271335081597784701551747469265555246823588920984581818196210536428888843159457503052173024287915781479593794022450628072415425680740401358008024168122734065116975576860518282082186135482365095071573878018053153019544541409166688152611728897617288902409424057155299482565504066247902094914278566169130787374686557987840595624634492320714033230832305166893807370502012904940826992273503161394955849502635971022254877233396082249362711875000487264403433856127791490810710500273473040098273401983972774451482703471326730704286935417586662717556967936913267203047299014679833541507709332888130076959074753481995327147348351036460101823532663763722755372121176586592140811026954673929703215651541095469575412874885047354089303709327820296140786430119236561288307201696105964371289303196610904875712401325048400195411007992519218942396671295753654429089613940471788405384687876049425921545353460081559981333405901781285105444160269087399923708052621028607262816263941094410752254656460805454116819682884019916080798802293586055606854668985518112019669444887166509600285584325992683398714129583011001307651938312053563116747852716992897990272925594242906485410222328300616710857735179650067040156941485097628)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526957153710230062337206717798674474235229119253836399116288 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13253
  rw [show get s18 13253 = 231584178501592337526957153710230062337206717798674474235229119253836399116288 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have bit11 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337526957153710230062337206717798674474235229119253836399116288 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=113 ∨ i=126 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526957153710230062337206717798674474235229119253836399116288 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526957153710230062337206717798674474235229119253836399116288 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526957153710230062337206717798674474235229119253836399116288 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=113 ∨ i.val=126 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
