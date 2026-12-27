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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95118293082253) (.fork (leaf 7527046280383705464964) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 18143082831885))) (.fork (.fork (leaf 26940249612301) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 31337759301653)))) (.fork (.fork (leaf 31338296188949) (leaf 48930482233365)) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307817394327) (.fork (leaf 119307280507017) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763)))))) (.fork (.fork (.fork (.fork (leaf 50031738707987) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 120407194837147))) (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 18143888236565) (.fork (leaf 15944730714125) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 103914654638235) (leaf 103914386186389))) (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 103914654638229) (.fork (leaf 103914386137229) (leaf 121508719730837)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 34636831121435) (leaf 52229017165839))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357582479)) (.fork (leaf 87421577519247) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 35736342749213) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 88521357631641) (leaf 88521357631633)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 8265006124671624741008) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417767637123)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 55528894275619) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413531813)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 88859811120682653817520134) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 97318121824421)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 128104984289447) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128104984289445) (leaf 101716168319113))))) (.fork (.fork (.fork (leaf 128105521225897) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (.fork (leaf 129204361715875) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 26941055131685)))) (.fork (.fork (leaf 26941055131661) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 26941055082509) (leaf 59926672416781)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 1433647) (.fork (leaf 34637904994343) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 105015240155303))) (.fork (.fork (leaf 131404458762415) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622097) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62125695688721) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030800529)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 31339638464533) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (leaf 103916265447589))) (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 1499191) (leaf 105015777091763)) (.fork (leaf 105015642841255) (.fork (leaf 105015642742935) (leaf 7010591510958326464662)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 94300641436780481776779288) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 34638576050203) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 1548349)) (.fork (leaf 35738222026805) (leaf 35738222026797))) (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064504365) (.fork (leaf 33539064504349) (leaf 68723570860085)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 35738221977645) (leaf 68723839311925))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905971869))))) (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576082975)))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 9371810785588751483038) (.fork (leaf 35738356228129) (leaf 70922862583841))))) (.fork (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (.fork (leaf 35737953509409) (leaf 70922862534689)))) (.fork (.fork (leaf 70922862469153) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (.fork (leaf 8412670172895966150788) (leaf 70)))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 57729259987013) (.fork (leaf 48933703852103) (leaf 44535120453641)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 7181393995))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))))) (.fork (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921869) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 121510062301387) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62128917192781)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 8855446076609906966728)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 117112149942421)) (.fork (leaf 121510599237829) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584074776) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398278219) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555816989)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555702301) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053766869) (leaf 121510733455517)))))) (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690018337)) (.fork (leaf 53332689952801) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 1859683) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))))) (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 125909316706469) (leaf 130307766132901))) (.fork (.fork (leaf 128108474179749) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 65428391780423)))) (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 131407143526599) (leaf 135805726941383)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 108807751456828358694338600)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136904835915945)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 61030211084363)) (.fork (leaf 59930564976683) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))) (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 68727060930667)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104127639781) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 139104127590605)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))))) (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 131407411994799) (leaf 140203773452463)))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (.fork (leaf 62129856716849) (leaf 70926084153393)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (.fork (leaf 141303419347121) (leaf 114)))))) (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669)))))) (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 66528440295513) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956299993))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 141304224768189) (leaf 141304224719037)) (.fork (leaf 141304224653533) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 139104664395965)) (.fork (leaf 139104127525053) (.fork (leaf 9335178535360133824700) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358985951) (.fork (leaf 141304358985919) (leaf 141304358953199))))) (.fork (.fork (.fork (leaf 141304358953151) (leaf 141304358887615)) (.fork (leaf 141304358756543) (.fork (leaf 9408965512754617893054) (leaf 2105473)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002361) (.fork (leaf 141304359002353) (leaf 141304358969585)))))) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3244301))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3490067) (.fork (leaf 3178773) (leaf 3227925)))))) (.fork (.fork (.fork (.fork (leaf 3277077) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3162395) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3391773) (leaf 3359007))))) (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3178785) (leaf 3211553)))) (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3227943) (.fork (leaf 3309863) (leaf 3375405)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (.fork (leaf 3375413) (leaf 3391797))))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3309881) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723)))))) (.fork (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3227973)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3424599)) (.fork (leaf 3539287) (.fork (leaf 3277145) (leaf 3490139))))) (.fork (.fork (.fork (leaf 3178845) (leaf 3277149)) (.fork (leaf 3342685) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3211625))) (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279))))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 647175) (leaf 1695751)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16643981319))))) (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 83572547584016) (leaf 86871082516496)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 105563317338136))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 138549069316126) (.fork (leaf 98967723868206) (leaf 105564793733166)))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 105565196386356) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 14227767375)))))) (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [23, 17, 5] (by decide)),(m.upC 21 0 [23, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 18, 30] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 30] (by decide))⟩,⟨(m.upC 26 1 [24, 30, 18] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [30, 27, 15] (by decide)),(m.upC 31 0 [30, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.upC 31 0 [27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 0 [23, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [51, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.upC 61 1 [57, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 46] (by decide)),⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 15 0 (by decide)),(m.bitC 15 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 42 5 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.bitC 45 5 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 1 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,43759800330,46181904453644,151735020720141,46182978195470,81367350284303,151736094461968,81369497767953,327691245096978,362875617185811,433244361363476,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,50583172648988,59379265671197,332092513292318,464033908625440,340889143185441,464034445496354,85771840229411,94567933251620,367281180872741,376077273894950,376077810765863,393671070552104,19596021801,23354118186,27649085483,55572729901,57720213550,62015180847,53959954480,57720410161,62015377458,62015639603,62013018164,230917039886390,195734815412279,178140479787064,230921334984761,230917037920314,477242008440891,512426380529724,442056560644157,512430675628094,477242006474815,512426378563648,24430153793,28725579842,398961164933269543421546564,55572860997,58794086470,63089053767,55033827400,58794152009,63089119306,63089512523,63086891084,34536232497912903700558,178141553659983,169343313154128,239718501879889,204529832726610,239714204815443,486040249208916,486039175204949,521223547293782,450852653797463,521223545458776,21745864794,25503961180,29798928478,21206896736,56109797474,59867893860,64162861158,55570829416,32174977212080062009449,208931102888042,477245766996075,490440443531372,543217001664621,477245765029998,472846644777071,490439904563312,543216462696561,208932176760946,204533593116787,204533591281780,208931637792885,490441517404278,34536448719079703908471,244119770468472,261713567125625,244119231500410,512434434576507,525629111111804,525628574109821,543222907768958,525628572143743,244120844341376,239722258862209,525630184984706,552018464051331,521231599505540,525629647851653,525629646016646,516831405510791,31947657352,33021399177,31410196618,31408623755,33021464716,31947067533,31946543246,31945494671,33020809360,33020285073,33019236498,26577834131,26576785556,22281818261,66311590038,67385331863,65774129304,65773605017,65772556442,67385397403,66311000220,66310475933,66309427358,67384742047,67384217760,67383169185,60941766818,60940718243,56645750948,302267762492004626020765861,274910391472294,266113224183975,266113223659688,266113222611113,274909317206186,274909316681899,274909315633324,257312835670189,257312834621614,257308539654319,556419732115632,547622564827313,547622564303026,547622563254451,556418657849524,556418657325237,556418656276662,538822176313527,538822175264952,538817880297657,279308438048954,266113761120443,266113760596156,279307900653757,279307900129470,560817778692287,547623101763776,547623101239489,547623100190914,560817239724229,543220758712518,543216463745223,279309511921864,274910926442697,279308974526666,279308974002379,279308972953804,270508584964301,270504289997006,560818852565199,556420268658896,556420268134609,560818315170002,560818314645715,218839483159155665702949078,4107749085576597720,379611858025047785011482842,25962752060549764298613802255945948,3723878398533908715133967536350,275657520292919820109484255,33946116849130403926242,2416744297419774144179768430819,295012731564574974149791973,2505885644570463920013420826855,25962752021863400147132925538177262,25962752021863252519119547878772975,305884946454854524398768369,275658258667057333818495219,295005647204103767823323382,3367337155829698736959615799548,25962752021863695240977312612389117,311907879299243541086212351,23909610725211147211008,2416152834,4026765572,6174249221,10469216518,36780085512,38390698250,40538181900,44833149198,3490025744,4026896658,7248122132,11543089430,37853958424,38390829338,41612054812,45907022110,129756600832287,116561923903776,116561923379489,129756063437090,129756062912803,402469848453412,398071264547109,398071264022822,402469311058215,402469310533928,391704363136410020340699433,391706724319651455163306282,31289353326164871090475,33650536567599693697324,33650680682787769553197,33650680691583862575406,394124871286943072905269551,33945864629959086248240,191337842970929,200133935993138,186939257491763,472847183614260,481643276636469,468448598135094,472846644646199,235322603573560,508035851194681,516831944216890,503637265715515,516832481087804,516831405248829,25962752079892577304348280902127935,25962752060549764262585005237047617,110874169668,86178107717,3179177518985515584926566912326,26714110299565811962184,37635807919851809476938,379619974628471217820340556,2079954478262363281442927645005,111947714894,86177911120,111947911505,102821106002,110876397907,20203726429766389912307142815322460,295012141304800008190693725,114094936414,29856974723800339790458176694391135,25475964284228668315065503156441442,461828554846805744978694500,2476177510334555939557612818789,494455678061052546466845031,115708039528,24339961177120204072243441976840554,23041778044314926414897535674814828,158197117715687752731464747466059223414,295012731600610359648588152,117296390357397353511685126152612004619517305622905,2139382855178826834701491671418,113021456763,82956423548,102822875517,116243075457,301056917940763964056211843,3793203039553154290014651683204,5709682305685905030576451060872606052309700999,291385511383846930658562441,36750364204313750999435,461828554846805749273661837,295010370147117758516138383,85080409585223917500413821525277938064,278084965896596592349352338,19797493857452180284986300823703959,33650536567599694778776,3268312835528038054057002471834,3060342529211794655077981491611,85080896343200216257398988732896514463,102823137697,110339461538,33057736388566721991075,113023685028,102284235173,2436495720376259463441191375270,297423793991242605182685607,28042366043830084112809,229723062631056051436032426,229722914912994870753530284,301057360662582140735721902,30550979072081988686257,1208819892635047853922058144707430148411828,33057736388562963894709,102284431798,3773395991840173693419877044663,696981374102783336584288512231770890441144,30551231273664879989179,15416443854579744614076152982016444,110337495485,3119763651097492908273139454398,696979375635865440794415236090395668844991,83086161844304760700203810415336296898,478750269027835068952154563,718439138061593769295653324922737709838769374166716871,5493038772258535019274134474114149925469360754050254410220,688503200024144884824359106164086698311965907790008817,228897248982513007019553044042270403260911838820633328863680208531944311919103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 23094584413070493611702377269145718406923795166254426337298933684625167344175696351007230127612393623298801758637823337068670306005830950452030096981471814350800128291503523875846332817041329977208761472489698199305614023194970761731207410416124465344252354062933406648191790410586243695011320697004918338267678472163725483786479167554517076472442343243860610914985498403521361430074525244252026519406137888028951385796102738350150382675016225147014154027839624344844209096449248707925956978682362767287310890055794604911002073128640611589455762765301567987548188367465218539159418531227511641088375981337946064550266551350401952694269639622598293937855545229438386410915693992416750338382324957259239739031579134421494048630039811381237289702893253795183606861512092330453324336682189025474758962503527259234746426051728491708206350736512904433024505518990221076299209772682689858652185747946253897999220490004113659216685286336767708262875709313692592147991052585172600877389787729153769418255094416957078941633305087781186116341886314361116017266297072605724065103825423710431413994305628539231287151992370263036912588234588085511179665939803216811276467946080574546407462264818101589528285352006587996072062661548932853112572746662488152009777313789671465754767121702113427812352529291334209409239456584554733901910107703089925691247200956455629078448691265121610247690496207758295997786647941409280291709154980359639662380255763467911719214799812436328942641217569051875313140718035904898227616387361224760188263487079800046734805193316379955461923190234471387086492685379202398647532869716149178009773110480656757128282852283901628366838475859836267300748738468830731920416819263289393490833710284588962904486890616771411298431143732895729732418279529284239431694896595270550666329628001388780226950470970353571717448443327893387087012073820080895318245166234206386226775814789971137281579554243896604168441283820528868965504204754927112209918339492439817798313831321222448542623349025016987201074607463396943650563758472029223952519095285980252080251329639867720965019808737270469672249645270545891071015868726580009585732551609096163315324748065144740636562782559809956098635662664831337282222339293844874775654127117040568542106824534730734816724206560203339435267845761063346827307273070217033191788343318380721507297487999736233397369580680538252521690592782504867694178125676385745443318651788614070975559858009967839082528681293461528078720140480246879291520830442658406827633391785441766870633719697000902598679218036931389256250542728617024062862648594569459728603542072003433199808474733707511811863044803533718620485295134380789333626865794108349541985938095259977311611429587110569041359620445880403147698446452102986224936422446862283936776061687168683122226411874573560889644874388939716486074479811817735832901778621452258331717410313584256920171759254791314102563754111945974586893999326225049376001689306003396811510923122888640325184758049942751726828426251001571123502953747034602641429272608683061083052892201552645487553942553258322834303716073032093657941306838135227937865751299718329615585459325651592826950576182622009766971380547125752385863028280451707780051956160350152606128551969556142533546932346136655433728347546064755382769781567719070890140314123257915359700896214337580081200154957142988431561659656537939708759769504728253798225997359448815913333900182153176839714001930730332383959453274095639312597954189802352635965055377289110533539048604016606490031121256294761052728942833302781802075356198134831952305941478918116784081838379426958242640929879557276090420478689224313621226173383194598280798504614166386939939636158446397691040327717635452424573908140162147783047493045863377479290752139142834091434364979936759956749594741548399631619980185168254109443964579983490222520643971028439231367045343404390946864116261569639261363727455750340932724371164267977191046261096207657321384139777082650291953672071389581974511723002102429207247407724007470436742813889829431796845458208856956755608360573116393799375738470632860741683364305970995319721685814801670488061338564606207378663617644242884380200647262210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [484784271504135513069195782,23446762641284667271572897463931407,21012873488846466820699227309609494,102285480472,3819501137640591898,696981373615926277934134157719443315626626,305886569966464981196739204,295004909280271238586569447,22473206980309387091223429402202862,301050571450086497807700719,308304126367774272855937847,2525627403204806843238224007992,51628377710592321761291067939345766804161701418670958993380210,27747218134252147839860,3783299521305122794240196154229,90989450219100958315668395847585992328857545544568,2466236504464184582819367490431,470287788290532664729211777,105505985410,8600633083084023788327799076557700,3644777174263631533926868587397,470277161668759962972722054,67797605706495997883648211980384342922,301058836672367999631790987,301055294375075096216507278,84567036816,3119739471842978618173023196049,664302963572076130396118206641637491348370,2139382857244862184151906390968,680645826161727554313344698854611398824891,81753850605307540441347916236635575234,696981374102704108421036125896660724356036,27009186215327559357381,302266581756288517379789766,3723877189608053071708579173320,3464721778320771480522722742756351204133769469075201416976670363390955,102823269356,10304702164991478401066422056653809,111948764146,301056475002715806500066292,4120019211105230444883934450677,342303518359537621838368653585219505883385274248091204517826270203,17931551794038570250519267783644159]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4629425257069173679213321989336204986617532502036594542259699211773665137772658942055317279003863704471646430435363922155632771737909403154920175013596227721673384894239499429140933722867101238061508233601734265344027287808579613920476013981609568775182014488188388819927344076907347434491763135679490216320502658179582017030808024402076159646356477502524782068263858353531426421811755941669461291003445803190145506573026073445086509757904916351115427863365710882205975669921929467388836777502284005786670421481701830256544627544309725462560996101971193056788983929801664859350156609561783425158922273385480282419431810582010532244334435269322436218773910696306775906935996985720311250655241190135383826231336044750807508331116778365946166234629125089611774890028291264501333787689140022207075693597083571738821455915226212689926678365009327500529768806360011923119308685201915353005367186821803977039355353985143812407474727777286774868332405950315365826124655419107485643618766795953680831176647768419628802596955268337396228268129060657796606195190447205048738845924145813696030951395611369410829659157824282167453166883647149374714805054661609470620609560192920206288616110667060796566445973140436964921125341221538964432490421118927818319488442222709515954578408769333151729007764322422481151967205771474526719117872727372795842823702706922552779677451891217065322556074072585189758517674682953469912259663554566452102786662961532245618474576390752954069697944861167724553152116339900397447516446759619422405989414702657270994690597325838625727061030822890560117115372317056215397903234866347893013088451169221233027563103639591238872258152358736795773757415241416323380833838398585824761187791968298209498490067276490180608233754946900705488416191831852071456201305355972316155304452108939899671036775832190232583340579670232764244344103363053781465646976156606877287167951769360195837539627547142821986745575957920729653917461877559134521292185923068497065363352209842266306774702071085085594453613898561755803709867029049390526710260443567445461043242744811458826108767352942752237186331226963983077727790500115250721490860194299753308304292833307528293187465423089211514945763304239491266132710621263226889349441020176738139931661203835595460216271005783561524097576072505251736792819589447886523482035816535435232116575389774094649896751585992244478694068372457373467101081618185464327894325117095835011904660721187411160923564906833578318636616889883211659089299472720019574584989246719259248493234314103792225371867234896964854745641564994444892468514532311809473308537977555201772994023025631637375513362150978015777621944631333084437041100959544897758296690865489451055046220066015247657442194655290073720960526775181872352083342721514534022496766106963551336986453071147814161760161547924320173960190181765346291803613372841402217259013305506339763430449203631789670048706210313276837444621152383667060)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [422939670205172299868496428559124902848360530892968922969979393108,3050424501049752422387882792021,3773395998924588214412358718552,111950074969,102284039258,3773381483992414502928971338843,1355837163944578456514677199955956259296349,25475964356764217491936660864537695,3525797111177821447951515522144,114095002721,295012731672674566863459531,3723878399419406515654096590028,2357267556681259363553881134352,105238109825016755720966204099212707447444544689430,28383000808003759968442144708660029086196101490454312106154186181332866414,3179184781248341435960600040883,46773449806549502104435078530350984275945695024566,422944491803960753791528386277824542274246464804231194479925040577,3464721778320771480522722742756359183477096460886166314976884405212666,2079960525695456527984223688187,2525695103050705262467712062973,304677644146914120743425535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 51582461240479682816943491944140984451708301589618794561968811516662810932651458917524598990136728531076580684894134118621081796810461227915558134605709720021027821413532865634961526854871482508689770970130541233024655818291279704442448495769963524176089713262293997414952842513981213661340602565348697855012714713782206177790832639144137658401869754003586841669152228462928976978004612422510337313418113218751294699803030150252868721110947657366210136757770520473026760308742214587082771770372966250112228020882813416191180455351370772060303649922423227656899757391310689888703389662520732982744294634674966549754556026244260101330024877402344504460366273531876329003415998026712391224975072535899916928770302191640430482624271568469764607896058843790721969210315808478260974560416407217824209211566277192388354602351022484529628768826461135735313248089580479102990763582102752866392836040342840947530023474746378698582511729844425602452884645598534395506502040483981559429578996699456107744117851689243016701752750775940443289864988798472292295885628417800978500378637163884146768607700482857295489550976882060572396761202715918933545269218098713864184004571862628206051983466607957667457803339891232559197508963204139581696139036564623126089384348996860352670255769583152857572783037860864927185573643997968857257229298377264136140330853001620953806134578474710639382790302459110357489216814740403758418049263482204528719644701167253883657084014292822867202692136566011546588882431598358369189813791604338858750121230395365293880723633992083910766455324258915911701336796852840920940854800618828339454494461187959830195338394759887267900430822714843635195416606994155109411889202059798234159586626489858687331734536711464711925015106742881436381588783953431786652515804193003670770523560674546259688354934228453858841410941553371323500533215924483784839293289796321776992929016656362475681257420598282603758730810976005828853774851278636203794380599195644442063465672086613376809753622917132213625390296579098410958410591159913547123677754639157949323942935063660856258315010840672421141554331572235175139980790986686019018232142047223146679139600380365281221212808012980278170361405639993427439009237367908443566925941352329406107294631583531945951283222578154596305182401540971004440248677983355777295277251513104690606061586847073137818708546040000214179341259223159037774145768541695345518623655582728185303331775016373047428426629166866978936815354656006530029597296704740476882694481974305292711605153107017617255523103370679225738002499544796275954854346233278071975055390570171804255344396119784867841299895014141954570757863924426909212128269620486800132479300252308831031609607015073274363718377681054609949596579181901872842743726673875234174687880060090596228866978319312886631461332471790)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696982703330274003277621201394617241900550,165507466301828424719526007485348648521,1733320387077744279796490442315,297430878405763610013013580,3050428136091370625695795517005,2466237713242430244858865784398,2357267557714277038278685791825,3169281252668854067275066938962,2436495720376259463441191573077,51628377710592321761291067939346301611184814769175241272235720,308303240906033336071001801,295011697718145550341773002,23762234693481031800527,696981374102783336584288512231770889918161,26043228021892487421968038046602968,2495908377567178661045159597786,37192671561568915330780,3763492480381408740881655830237,302266581756288516842919646,33060294644287072671455,3050406367162458202950262494945,37193104116044647143142,3525793483219698919142050633447,29856974740725743986936139547645672,696982703330798953933988280747377105999597,30830530399284500837764638853994223,16877015031739133515244394089551602,301058836456188620449814265,14273604063897564252413420498237526976251991810,250274653576205597506574090,24989077542822864908519858592585483,3773395991840173693417729038092,70456386216624323759461067773664433972,4090301387899555467252321818423,250275686881884169804551996,111946929981,372358007887384040822150975,43204940494870398008804077117526120257,18012829986470654568919876942698308,30551231273631593895749,115170383686,94768240455,93911338255031083495073074413760154267835866912584,18175089262090942274859407107987285,2050233037134693367833318299521,416357652343695384973749638903093981082226014235812793366944847773,2436495720376259463445487064990,461828554846790351815907232,7871666431262961867606899275691168891949132389865139902402,59818018515166774244110451217749121001,516738452438599869318184011281809849089771893762991909744216283127,232516745568733182432286728691116555241579540213077766273250261759110428137464,2466258268523300452168195282938,30992789678531565930422283925428221,1295944143566109287074501634444499665000447]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2077346348814394330041206673197637390535590476513974298939612516763056693226657564849118239437639462532369878198176157852864702452313536753098166926502822116011944597140006819648023939255243749077152459380181394073992155280828529105447552806868087298658131202669601888275242288854256088535611664071109041184419915114315685206500584464897468608647585727339564154828091260900534786953003211542249631869208036016376587769824817484958836310150578896272390771233652274195105250007654984160671027729392825418685549725119385110262610459487301720144110074671460369117914267209189264492923773916375751562321976859897294843533030507014146924314525423459387768115885680836820363680959389571727869188918472367780263262088598125430866834759338757430212247126977097497320164843963702662451623297018017897207823155843318102208611237454161468060401852812892128760349113074672556571724353417004872699238948295201292192094171314138802181135166078655071584467345193168985675431849804049508698739334241671854296676137853858749970006484082072320512049564748993542205315901366213948238058525867900525296915445920107318068614987418852368292604954392297911395743932861288611277213823534268552031170577182774557469622616329163088348598280141358530409705837271704732806926966064003801406823845497238515664286355706086670881905455823186465934109509451370866373660561620005122141550288557994695980475071001675197150288628873993016212701697078136658468742949136448966823293507862204866548484684795588243282816635832945257646413749961934210983779756361338035974009554459819780680211780698741965764286858210114552207988487880477919184481875815708090328128487845980500881642963108770514753995016794352229709166079919295298469789810367218092437941951003808907163921445230209470652338029706137621079849682261503990708690337167911181947506311751826694569456185470220810703194052703689297733760493790267787393513724043408653313248486761455586051711349686387827821798255357303756368035139037527243157361544587117814489799087682995452528933514993385024627453778014033187125906442169956115725537304766804585708404701628513363952369927500333372755467937168768650019217058021604806116754968793447601538991574835998680659834509532209612590361799867970913860803766642483306408877505208367953461232832198110909500487368276529649899323525573482138388301078202197392034355889535430207769377651147304498945880772713361658243297888954170311267799551811357245316555147788285058408149907968974764213272827851776239327878442002497152835418481066346201100865584143736777791857418553639518103415828018238007338543827989693822383900285571215470042045521251190551129107710416261263280233243050112894856345354708867812784154164420277924251975320085037239163381530459515099505875102063172639294960469812121835042138195242602427960638361935503265754784321856000842475578332440588288650692504806380810160421706130573368597147195132868359831170168147745188103819980003709519984507802312563790277548123558030060009397077009424713809)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6302379014198233413446985878334282898970732625183230040117,479948568225676996370372663,301058541254246842370398266,24989077512598686292362216031295553,297423793991242607867566149,101210691654,696982703249649478249851455884525466818632,6302292206480938059113027149826067982845910068339450222666,479958604479581744309409868,70457359891139638563532955323616925775,110873778256,86177716305,696975387951878086046353748768250269407314,3179217422392036054068375394388,115168024661,696982703006230821012279327862065770960982,116242683991,25475914766627096899847914417199192,1938453072505124126963317885607733932202074,30830530399284500837764636974946396,308312981777792938081491037,461828407164757958756636770,1257893376615039338133994248295,301058836672297609680689256,4248764971648702732978275489897,3783299521304960605267365435499,295005647204108173386586220,114097166445,2047375332365407694500056957029573159164014,696981374102783355927101626065835537733743,4129908222390964493305439721585,2545513032866859723422497839219,691534197451419366315262964140858274224246,227305210955793596409878647,3723877189608053071699988224120,101209380985,276871759909884336914339963,276870283918123871910336636,250275096676392127540926592,3723878398533908688737902827650,116242880643,2050253591235152467878991468682,30830530399284500837764638585559179,3109858930269051490465220040845,233954513109745966134220712234801731727,3763492480676610742045980366992,28558900509164714133691705498048658,3773347633478683026015574562965,2416716485631858351272060950679,2436495720376259463445486868632,115169990809,379621450313938518376618139,2416744296976998106867177789598,85080734083956028483959120700346538144,77103986340849304360926141043612719267,295011403236850093464885412,25962752021863695313052498836363429,301050571432061101766023347,25962752060549764298616000473766092,64282597970344023908634002757009462418500968913416407876278496,102821304600,696982703330828645146361929322973008730396,696979375635865440794415236090395400509726,93912720993800165649560400498814860775237872949536,422945295273027782809217418598189300610639554055791615027019422014,2060125676673734074760981289279,2416739461273719756106645018944,3783299521305122770042350049604,2080014525801965732134944946546010033035589,2466271570988042082564615313745,31289353326164871649618,32027223089113253714259,51629064439218370151075555157879311546259288222088447428827526,37192365281608807651719,3169340499331282296842927217032,19797682029174297879312342805289430,422945295273027782809574333979837463052256690391640042490830428658,619652952989465934182171203432610976203060933106113023]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11356921618049712503450354893599619553277393462789925019792629110564460046874814556834627310101551689994319517188256564801644532529245141094992510522996085061362000494251906302708162366777318315243595724028197997737607129893409277554331805158573471833955945365363742788791742132043447855618737769684808535823936567679622966332743015654350197338727562451085093092643008528067155065159070208598631424007746704015061358112882840478374808965959684619735425870275397265451654461040812649958788304508046279445228326198205312528574012156195755237990439198943507479155189401732076575689739604781685286291915570620810736532717195463877079037491653423799588408807055437667121235457614945721546560063179214139883532758734961894988868481574625928848057550477165730529399794221500438342623952030615078908377868819021765931209706775461642652842727346375193111947109305993178258648757727056266628915689272988752429119159038917142779200771096695672863908213069489215410594525891328811292763372640749213887965611444197025561637967211991679204993077854447564383910082495949779234028451279314517416007197838616553644998064647110358554090881525029722649368377279771734476581657790232940213907663857793964185872477442768464527345100743543117492221979911416826603671389600203971914671824828215091633457026995010901397373694332024347802644150072972255125881026585820851259676827154334089811766909225000359133116659586509990716788360217017201699972541632361069790758705549393431080843267253449922864619640914024034052374797508007695556385935487197324633439146136339224219133977587990928493197957339087875141846874530827739774424309155436559525973809310037881622321974011299596905752463108668560680005036810552493089916726070807341679477377121815370276769090161161940922342571116697064848277302464492480535308125935929202447244780813398594316784183042889334780759479696687412755673209642389248260344921053901568707613885058358018348892746486208683199690117860758072486765620340588329942916171266760052543829801583746310827590621568656748381969881386457752939357192245732383168995848737707505296545413680274318065192178573797717915215195897305930560763066648051748165089693889106421097956494360880614594128987311016062525739601964964159192317180837956435611083851335468823705933518766761862633428323774985732647745901364510899083279190749456366505946122898997619643269929254251655620986312731731620503244553492951576817590724363813842393021580630159111737001311527074910397989075215746934158293234021159856215018113530393330160030339616792277769132684236846476541359910494677280714639237101051788769498709979476526180475134513897344935171412398546403832733962962199573619480425196280473907038530861870791407225308394486501041525528808669342356938242005950373757991356473091324149033474890448543896253086891941343989537563340761070982219649696894195439979883272698668947585800986104760659996850162622630178003180224698085835795934844870789318442693363704182132073269120692790734611465672777967410736562133453242839070024440542381035233022053634697684459895303071824636300785830778773920105874894685808765001674587791664222128)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3109780340941191465814249511437,25962752021863695313034906650450446,3763492480381300654491941313093,30506011840789780536712618435156553,25962752096817538850997489246411339,111947455090,3179160593728676871368181160564,162184964378319173067663356096038968062,769333010381210957001442328501600938381266225766767359,250274653576205598311684867,3763492480381408776077034003204,36749337333016075901703,3109852885197285618142229109512,2109671086638215580390232005386,6302292206480938059113027149756743340645928772945099266828,3050424501787622185336264858381,30551267234284932995854,305885979580639835958942479,3729382960772815635,305885979562621034839186196,28383337879747938170991363476205445248722774451954314475257136946844441376,114094021409,305894981663805400258059042,113020541731,86176996132,110873254693,10304662483201962970547870919432999,295005647186089369313844008,253900692985116129179114282,28558900526089675536221329599470384,38874100155136727076041580252623743177217521366360111326699485567482633019,241814238730091270764698458,5076199963583366148950161777646853663342330669788123667339,2080014525801965717620751525415156205394830,251480184924657298249784207,2268127411667032521142139198352,461828554846790343225613204,3793203032468739777816115026837,51628696565453466455393635024051993598824926470171126511442907,30506011840789780320504639868672992,2416716485041508486718147042274,1822468994867658184605565197283,769322779111442632174985294587294225901707772422429669,44999341439236139977655120323382916724658440374793286213606392,368634604849522150917176294619223403320491328195411419208071748607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 39260984873262984612961514320026651505354064126680808510962756304144388926548688715856740357375178024805785638890825816505274961890554435834570175063250053106463847929974567923912317304092752128009964251880050647670847216424861255803090758531634399329555149248134679043219280501518161081045869817566388581308193958577549920113662271887012930045456871429642197639120764844533613828226310823507068879750915917623169659527866649585283825787052909379269234657221139512564794721463998226496280711020390635160292413799745245414646324621847873663809118163850877355169202556918592556240799219946440155476060403808194202664501083206599063733399273029170286957857634861171034961619749442017494563423265158444538800893034739314253241249213572474121982307905892971459495838413964214144955056767698755382602555077583607199356551002903165066176668061673090857988843312359335157242695646730341519509853751390206277560003818032207903899387858874913954296054341127286686436447281928422207613240188021881880010570335881088717272720246708638873681794372442558811039349293360563872252067634087600131218626219944950118208675483241422624911525797960551245090767786430407285217672572556027410368833781915144410441168210479247549090854119711361699964298363085428995983548273278716335901056870086610946162435486784184209567466635481745325272260897030281160599099207617929219845478285363645604447959355107570782231179559090211845963540865434517142768533776570732520745649040961291111574873495563743857386746834076422763050941307196674560580465172686973490687782681420689071820960596923298563905082502051939628973202797122970357536308003450600292594567226380910417855888496420002810994764890662177343769299003732460839818514345313413633581419999795817875506943422349270962710985873346253781621225142803625399661011606934605097622640949057371466144734609278127196057339515930136910461880630243837888944633897428084247031259937328962274069183983681136622703351920339135657560857864182702643023895726537737474833416486546267521567246589212700451896552463049884417268630852143930398639425874095203383793697551651462446687772627654512168199479163533462960461607525635099053667311491769642878893843626594458378059823469117526440658888808332305416501569219818833811378773241983821419853335940862456347076261470567340857006263621252613642972385525144539692273920506969021442704250108873585949293028112879172277420902483799316670108482775565159840509448090611539799791230805371119540074693250865215081529152432964828948644333548447733774956321565928490247071880047035284018363176482974692748225335008416114272768850574598042368523356349445058006086552673541041456836177231464332207328900269521445658813446443937711070545205887117718117280401263597217423913091191473028867837355242218319063125178700006900960468728654755240600594124104200778492551145636402499353672856060989948659540475333091450936468767726089433139513945908643715794877880444932335843314258073048496547109247029998095020410862044541)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [29856974723799011120428926998322289,24583548243775866126092999677254805,253892933046519699504816912899402800420,2436488466673677744486849551653,372366714822651027402136870,2773151323824055724554484063528,2466199027616526871086307974450,295005647150034184015813958,5397335743342004957008384139956039195459460423,769322779111442632174985175730538917198927811570834872,85080896313544063617944993504364600762,232515972694485141165202266017313166983856069794294702213081832298116552072637,305893801864919384413314495,34831632655246777523649,1904769038951413483430173571844443181637357310562251110358499189697030670679023045,25475944477188039748974511996181958,3050424501049698372594478259656,3773395996563080669823899803081,696981373615926283982748220930853237169610,111949290955,2466271563903663596975080742348,696981374102783355927101626065837685218766,83086648750900355681845256572353125840,680645824944624516937202231289189549874649,301057360662648111433391578,2436545287220325404174139563483,30830530401702795198825277953580508,32470161148251430591966,696973397761173752458366480077895551163873,30992789678531565876407676504612322,30992789678531565876407674893999587,84415795448678549124518348053125012964,454574999821002989960437222,29856974723800339718409370964762087,3654553748068777187027413114344,379620269776376397172645353,1747775316915505365225059051482657567088112,696982702357035260997469970379629954833906,37192743583977506774516,17039707665120274029452260965649984994149539320,275668146031837441188994554,3783299521304906568672933289467,277177301540709100495985400019203005951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 106312688958433051670950871351842405934720268930009575772347673967855470407771009137746628349669546293781897754450398526246081368452584203716091150510034880496975809270413146320750870738614334174509473043417053356306797269556728504389241442011598071876752362564381268789498543256441917969894549267427274617988039165553125621321954320937736136352939624808791532198332382781947381370019407427189792840739538162986247561023589473391745465260664162848950636524564630327314397316497925967975652231413964379135190021192116743669434912707241137465043410173601551438669533353551531937595006374284189810603883394880045786944092058348142604080261907941726409602528228053753883874085328653225816161493165387730006398431883765014329523650859576209342030405113468294934896749380888002234596258574050102757317135426218325880359616640567538354542314480616443251905844829527137291913213326933698124963439403641442452350555767178295440370934302055140310488098114496820057385369319236839760541632060785678486352019261538890956820994335841926125100503848871563305107909132089342906774986769298213040676184282656700097538733981314667722722906551585998451205234144066438992361550279629661032848719167803857254213919814268702633064746140823038362089946117162507078727608265576428475375745662636920165936072039580918390711424538724519942220484060186698102734282200554353285446644883844736262645706298883450133519919469152342045693771460810828163112430792355429299115868669099240033580865681424308279238421782269002637766108163686413247091943886166542933761222773167726313227053436603424120951031236240061606893935919701997707478710353152991331294034180106711484464758964406254716870065139104618338221788523542041434012414762696736647732332336073140211934423129438287226693035510503448926512468968614190135551608843371638876534987156475547296663286011992455570048152068374489033965984809144208175965789486001789289318067726292894395360309976871760635525111169243491680037118185561353761983512601809243452832034329398693781551041540576441505013713127162733709188561067243465705062468975400773891427468207618860388595337012381212527520562345642443703899273125298284573432906372644182775289818745558510391851132679710861363994980139537808157930153688933908032481153344991570241781702833783456704389415611578331247015669976785512480292705859412838287256066901328052183836833622430512588479358741159339441328868426640773404738353943180349960621106794540723889131931941113624131690499343374691564465066345728676800264549200364111855214404163653595305583490679056824417984559235518623108740724110513900604448886957996619823174280907132797425699670292505315394631273750370704735131455055228349996080786942055143636874750145312521107492561477484168412624186210317602626743914485201376992406181815289199857928003280713076603568696962293808414202150354582196847672772852727117434849496538320676087017644520455076507039302528960039738720866376617353924575339466065800)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [26043881735241000870702729293340162,85080896283817780883480220993607147011,5709671402691565407028321741493552573827751436,116241964557,114096774679,2436495720376259463439580765726,23909826915584906829346,28337117550869238259237,33649779844097590304364,85080409535713575534610490663407591022,36601258895891119218288,575684125634500245884322912528161283443670006900358149480457154794885833478526014633080837237670541401717,20284846164662158320711406885871224,2436495720228649482057180454521,23909718829193849740975,696982702357035260997469952365234935013040,696982702356688631741398027796764844826295,305885979580635431469424314,696981373615926245292694270235690526580415,2297839182273679124903812669126,383168100815253521239532163320635263188547134939373258,19392043726113140500672379533663950,83086161844304760257265753474571837148,33059484033738884521815,288967363785980987213881177,285338963392004954627022682,32321614270791040507740,3783299521305050712447506161501,85080896432399606458278514808098430841,232139437269527187454074783,3763492480381300700669818609568,256314707179050564649099169,28383324404710113146656845925796185612013252308488699568635859692648931243,25962752021863695313034906650058675,2436525943521749829172438081460,696970071039894946381681397786508253994933,28383405299362669407955746864672924423221916099311432937510746310204202973,11463971542959452886009081789246218197097455584,1047163324318717506474645929950271593900810334275320269992316166707135090900074041765602271213,1388479678341478050627603631344691231858671,230707383638562827174411651508480735023758440809028039404396359918153739771903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9602179553612666263735380881924028285345723486797624779297320258254762608819464254581618267448201372551982857761590416328408684685400870971399461559755984896587477376299657621476051789769620586633981612361750535072300783137781966615247719415970470346078322934403809986405877206714584302231042407366221463197949957531897947061779318061235067226812217625648524815982903307031674652419813758078781723554241780028499295611282164432458197533177051420232838991353283341748589546855100384656644768126666440996650360058048528633715413542630060007168918529958542409808367531429757965272127193444468184298138123408797148984259406626992912788798448807412006790607586265813631747251839432101889783618498023176740812702113120406819231967982593225107015999714122958966603866150199449816359563648255148325365761267063258222668829257364004682448049907514722514035691750430923938617146345450632737451710978669337219723522376205401487603067382362108120647106246866802908535475599397644952070938059715212228506271269450721105552571558053058736029537762410644564139563116286216126128508130646359650590559801922654230102944179237320252083155322466389369674964314021019351392719627824143935156405716499861794643583801479594201116563840343483857264073732291260324866747890070328570836671868138893556324795176349234946006943889133346029773128232993205303912769796821384985818611261875831114142616795077006489342677096721184044315737315399980989009251782051907205679742812354613779258674482822827658352112169433868559841663433696075059313879716613746651332221960760112419240206434759937214703019647609461839831767578728542058489822171691771209665859450778576301719893589838869272863432617361676105332636335061537093009065021003769104028596435761328978396738044603801776006391292206417187664363549498642174615825076091405527693667514429336566664606853379759477338931587182054387229115568286752268669417760983790680636943448024991777231774044182875926475739444923477756846295062460672771034312200326267413827553463872898511496559522436780079698578448522196740222438797372868878418211053876474621185004867807066103376841151607195584432528812290488081469834885762162417813435151920452781862494982656114807513700661597273127983360306932187489912496622837333558907171719321141895660441732291113905675390903520830793158073087282719768798287618671317036627854674069351603992484598085542438624259462729222886454945938082859057313679645114039205680618685937102379828643446027648475664253872373893584908804582704179302408394896489497513417248608716827454157560808046055395423031488959614533298097749223737097349300120136446398306259845429260881403055541519816952444257760845702249649970643104971057820397518930598771671173456510172058866906265661491967005641502440382043547703682892920669256582942684626472005795008476374364684476733042181387075851639768721876789664257831998673774181650281216831766769327844821037108788468048263610545103318792379507192166434506829910001900039593165820711874428350839877062767639668243358053115233049765473993050686748)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25962752079892577412450068075028514,2436488466673677744489534005291,37191554706249825001527,34240472037204135485497,102822355003,3793203037191682791817545261116,3773395996563116707419159273533,3763492480676610709047746142270,32026394321216353148992,25962752021863695313034906650320961,3763492480381246595901639008322,422942683998660962427468466912663558633249763560679565313577328787,459410703171527897864085653,33060384698677232181399,3464762923568592079968513825024353385115249707979804741070015459238040,422945697007586746081098874417845866662255602617555659113507332250,422945697007586747542600511748748784865940435333838678769439875227,3464771153100419091149797223396731418194637240925199900622659786121372,3464771153100419091147603543660373256060880139792402573311898289447069,3464771152899429223999339075094202620831476640130647202937875104800926,422944693235270431290921283598426126850651968644880049715423748255,422940876193427025596837234670820299132783169364831265120394158241,422942884865967385019773875600734930364876431441207018249801441442,422939670965385880436945101880383629135404182680307870936197243043,3464749760134857897520693209114226821668712389316477112729736978899108,3464762924171316467169030448867687280472752251203402181368643767771301,3464731657776627792386271781386520385408156099866349661912433253687462,232516303816527067031641543135971836039720053709260278868070372049164721987751,3464762923568592079976186976245625866985067567494074119027958847119529,3763492480381408751883483226283,20203716526246517828588604154880172,34535655966783267250349,27451890065298370404526,34535655962384952008879,31583672463447323910320,29517529023204852637873,232141651671581512439570610,36750039967126250627251,285340291935891636538876085,340930363327552033328275638,319167042423477278177632439,355439244482730615270088888,28383337897848488301542588871940409068259780500337503864045080553895239866,305885389230775280165757115,372364058473490014717518012,379621450313938522672111805,257528946796054668970467518,297422908529495076428685503,308303240906033340366495936,279289906697023172663091393,1257898213499540007081870237890,3763492480381408787059264889027,3109856503562975099229216088260,493256788495342665231179973,493257378863210619048632518,4278463442890525758129441546439,4090253029095270880087980482761,4209143638755366494641562394827,115167764684,115168223437,4248709354123799555275068383439,4248757717651027156438692470993,113023033554,4169524719433412293938318614740,475123491568991181428039894,106578550999,106579534040,484794307758040261008236762,484794898125908214825689308,489619974782594029768024286,109798990047,422941679662461129174889657739475312503944262415320104784805241056,422941679662461129174889657739475312503934591008763187751407591649,422941679662461129174889657739475312503917666047288582942961705186,422941679662461129174889657739475312563367802152657587238312616163,422941679662461129174889657739475312503927337453845499976359354596,422941679662461129174889657739475312503929755305484729234708766949,422941679662461129174889657739475474882065753251719232011480867046,422941679662461129174889657739475312503910410425362750605262823655,422941679662461129174889657739475312503910410425723069363121299689,3464738239794881570200696076201785084075876328011893304350841981116650,3464738239794881570200696076201781760032202458982845184932933343387884,3464738239794881570200696076201789071759863682759512015785216961683693,3464761278867503783889506933617119000720332124085132214830083958120686,422941679662461129174889657739475312503910410425452853385479069936,3464738239794881570200696076201781760032281687145359449270526887600369,30255578934535570727154,34682797512225863114995,4863988760683454710,4863953572553269497,4863988756925358332,51628377710592321761318298506583406045065629100001828149666047,2505892906980683546669371760896,4169536812676645655879899422977,295011403236843491831718146,2416677798529620899475105161476,295012731564541987458785541,19797969280834683930549271726268678,897986070980790432665326748704344868022670013302513931,28383135670273902713889389901127871748250651170856918535643706103994523916,3464721778320771480524550155211486972661465685786443240480175996281104,1733320387077744306186111590674,20852704107499319129676703869444371,3464721782338263719726703407841856665838376524856033083841713141981526,308303093296032159240266074,30506962616218127946426125511303561,25962752096817538851023880478269834,2416735833167861145145346498955,1047163324318717497426732377431655179072969605679110210936150252131359648292611867096321892750,1904778990607145312579746094237652523139951631146492975972588140152752101186085263,232516193509913507514523473545081193153666109972994126753914056045768228479378,34240472021809630519704,232516856212377343290537090448179034233508064315815843566532099212010369327525,3773392364619938926575146672551,20447046011897116604632826269278633,308312981777792936201658794,232516193536888264727810937532948195290986106314805937519260513685270443598256,70273941125638362964091115871829305778181784143798501899757577728586153393432547320568048675716342251,8578361953813458876463898603809874252386377508710354882033275147007933139299207617429439216099824,93181613428562370501062331735527624604066161369590,422945898291722976323758250529768166967621382592619057887654453759]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 566325913213452262696569170648224990015747535679657283082642717309635163477714055715592403232756557321467020282565812874052715390387376065623612214896217503387514570310472800017451625862105796512117151518178836600671536656860399057603409917714644138211615118138169445378085282683704873226724876325457347635774347416094525430471256808228659875578424470213714249099850824842914528772981758981963783577051867365182491181267850856169946427414276924092960366498397085815239823787538567951068251966530025195201357966217326008862938808502946307661196987294430965061976855032262374874007530219276193329114932803670434976864497499045118883764761367662626915253333503486043563178908480959790231103135763128110385133069648874102471167605272038172744281138764064364682852274161387413088421310846919624773129230371696315820849458702778463865726943154214704913629632647420195483952403729458261237080741926504668784183520100087247635219685539022770150050999614478695311509358002555406624328143500213298781024502088221351771424423208044537651067207143423682867880539240239599385340176240861442944922698180469544573523917027170225377908583848038380268439711888695606122659935420002505783544763433739351854822070181494230877879820094402354190591646249848277571276892642495290929116482283936937190615762186570674697430635441610023282465775923245731456618049938145204296203763502330143524217451874277990980104459143873279773341553934905533799597426880692816760315235172624742047042072579558657193282337602245959601592432329582009609630039064962839818515204841997368170273455062147449190486827041498654233222773579829496991963155044984054841910929643181982893823064457147466796737293135582949569619814436453692685070106961464783728911030610864788935876958046212084838773687989424914413563084625773154216819148410003471443595589882827646621713698202087699304537025288679238738647583092054035824297825669360909719170878680491226685987617978611984040365679848411683330951177639002447776728949172592291903775042319545252826628960728262800871033172470927051488115294905566842929706233974299126720653614382209832882677532204997678296557624008807757421162593614035647933456674982693264955469641256835837359400619201576948277198177825547795738382606485642420043562269309070616796499278784856619173286971353095539876923935163836638880004952762637680966148238223030380399356141292261869464988904599154791973769262267290280916934907311523908283109517677650943425063838991773542289689746390924597916807773664743541243034908754161734315629233360151609922948172051035112568354320611772480441166579110830429004017369120739076334215437219878482530921655285468388929984941324279965291851175233678377301877578832944989710084089866079675604258146033173236737324596038920030366558116367095500575281100884312400808762711263201089169049833010129370153707136510526464073543805796667588867859157864273611173531651878376262582458492469752388649523173200922756693376517285224615372199712649150263709588541439324230006963520668548225040459843928993581101073669145265780406389288553463688546761894449245934771987988593509948650206358245961526888239558142734643000156297871425781935986353602036346792241866474908722974645839774211507249722338982643091624391106706161481640881819454992419466277422912681172205182480077007884414594311794376121687592646039558613551873665230511361334579690474672)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3763492480381300689674971226639,1904759990927122888428325059408516487394289493839515267995535608623972149608587792,37192960029468036309531,249913038346299138246847887147439759902,167502525477800362327216208234809532978,34683139858365310706262,302267467019816075650638426,85080896313483610685307660605618070114,2416739461273719753907621896805,5709671412662073875523515135925491547635229286,2436525944407211570107343938152,2416739461273719729718365954666,388084079814264776556421740,2436488466673677744489534300823,34978377824552296489637,85080896313483610685307660605617283752,85080896313483610685307660606423376556,28337333651061303845549,166173297343346817027320409715485778615,3464744822817594216338600118307013999953838648031531064487643014505238,696981374102783355927101626065837685744407,1399409259918295420372155219907279434949401,34388838702500582400794,77103986340849304360926145442464539419,277153449228916991009379161167478530846,10304702164988674459872449950360351,460619480228118677377426209,3763492480381300674281539543844,29856974723800044570495395517997861,24989077562165678022353925388542758,10385831797359241744817104956597032,680636517184281176642360187802761217319722,392916535835196397548020523,422939670205172299868987164760803091016908530190281435657905906481,36306615475246240867123,82955772724,305890702469599640033043253,3109858921414632362678089491256,26043881727984345999176293940339518,2268127411667122595333709865791,2832520458062155433599218328385,26043881727981984815934859117732679,1125473186273193690495435806302118689965776031868658510,117291216067217618419757989511375169434893341107042,422941478917823202656249939125197714419054793863686185736639619940,2436553755900015493231129437029,37045314008291889783656,28337495925805704815466,2297896001934901052658784936811,295012731672674566862414700,32911838036754411627373,25475914766627096899847911732519790,2337507670653596706381431481200,295010370201160965587346289,232513542969675729224690364908639663192497926718349782033907167425768608506739,36455018197933184131957,1904761801062291294081046012595630046028420858601580433751880697507538690882413431,51628941764737447369745643279388232691373380043807627666531193,34831632655242214122363,2436495720228595419067758453630,27009258248725089690515,28383297434891423773023155288079063850835231444793730059958200222516257687,2357267556533577324573147833240,25962752021863400093072131648693145,46773628212527706754082531005969578700744889148315,295010370201167567220515741,696979375635865440794415236090394057909151,25962752060549764262578405214036897,276876482834883922386101156,27156489905753658500007,422941880529731630979194462257876556401074612385445424980523492264,295009779833293012843766697,2268172147088005049414071231405,259947093583189105867269039,29856974740725743986936139279147952,3050424501049752422387882271666,3109856503120091105275994416051,2270449032992933821782380903406934020236220,232514426474104413463880291000083863075193398405982286758123037892474182050751,34481304692310739782954165007098817,301058541308287839143502787,256315592730823900019008452,229723062631075845329593285,301050571432054504695735238,305895130084535885419652040,3464721778320771480526742407667483327038771213035517665022854034629577,2436487257009826217531498341323,461828407020607583086945228,3050424501049698372593137066958,301057360770741099560051663,28383337874810419378049507371838526340004256911975811096130622385084965845,168167626293139806569753700024512586710,3050424501049698372587767833561,18243686561002328203015378067816971579464819677,18243686561005654557808087485114705637470839774,388084079850297963568538591,696981372966780223431342817348940668380131,3423140386208719845,3763488853161210035830299436007,232516304059174816166236888038935831087179469236399688539223117827398310306797,85080571794990405781694210867874374642,10304672454430092956116870290121715,3464762924171193846565635178352589169743185683925630863738562772476916,23204334450932379557535878146892790,422942483254100856486645522254274169866720045489261168620710667255,493260478438632557954409465,696982703330798934589699265315005591987194,257528946742000473762341884,3763492480676610709049088320509,3723877189608053051911195862015]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14997514987023106637211449822843450007158325920574228228372124985854749167835120015795145737748490390265922576316254955353542635820681075814210171565981016000990263388930691791889653710599738253764800215734296815624015563936501310863952741016437272995318006757755760788940196992753352575112388150231941746656714032385435540746984109917919485876370865450348863697465321011618076472501646758151695737036715395789792189835204067056505357917548221459464966321774073421647580884836431558785747964683778812284379047872116533955686144543815823041653536928299185007639516548153135178026773147246310619258289356034283138731767205894507460489361446150078416091752304419123680829809779103010515182444770786518869005952940478790196868610480531691017252840648767360118894482594202427273726969945361288650294280368086980720879114813416545314145798407332167642582157187771943836026524378288727755248667979745035183387869276855887383554922367332139486963615634489822487649957670066910395884346257139181581697172651098905064798926415598662555583296746621530845914962115245459914076886759139098085782427061604565977036113222547495246225387500143041342655621888252239586053252067042069144606438422510520538720933927623665681258844336105869008217909359641179155869791556521404712620466146346761196735469430540016353386525731266150650987953395698021769242070182331629044947727008694865767319105340708708508667758628384398653330946901607550253153475925326330076321325290280584835340811106596258402675880997720540728553479327645516517691840221957206617807135696957709546493569396432305729022590348624910935904441637502223886887062104720941740501832851157238625719804138456196278126164294530357765301431149058664618154638281587692068510836771684760403484637666550850962411617106159493291737151650460995999154413690217612033309417805815398285646995200645941459079963913766147524067270816700000647860137405215852368499392085615604147586082133317398042948269382878587314558769795734130295364616673118131967989142554513745700466632959699941165743785310043327029140992938103304699871734636474084099330812400942167927293303846539976169587225126202774043790690682413593333477657419935224200655715780745175385820105862690238121654813927209902983216916289834398931581840068444218525466230355269029484307244988167634282796615279032526900689233966313359580867169686629926464823212287967577189629740351142662351447853101277284783635827124544430304677894270490019947300384359931503857731237420580705700669194800057904864191981030206595691948287393831471161088936817418462703493630750553107711119923087359827147906340762147757916184267870991600751806343856414730681809701056804018424408388469926779373449041089602536059355308865403375487621255124223407592183541103254716317259720724919201791524071085994635814563424935690738392762180472321600097448407356756580560732525849079914515316395475497292356033355368156197692201261828468565941902492547920275369125965255066140197555720440226304429883596706831405624509309970339620179338990773954012226160039415135095464409659428965062391004936391839882039157692932346191160291996863250996353499102801932427106277979945939041226201383002563919903941067853183450904325220455015403904947935397206631893160549135989889373424970586430301267823217779632865078208840312912098895072757280373926493688425680360051694963265316)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24339485792427016597706669793256449,2227012519653604516969650643044061765903362,35273525729731649315845,85080895838114635599865756829499794439,301058836456188616423285768,3763491271455481086042254517259,36749337333015270106124,28558900518836120726619945607930894,25962752060549764298615998326023184,305895129976429699126928401,232516193321132989542671702806715634118393589740566639411406924050368711369747,3464721778320771480522722965927166646003336049339873869526849803265045,44214974365898902536844484252674918008472383726616,308303093242002159461770266,3050406367162404153156858979355,232516304045719527008376365061504135847595995730269913914824139600901327561757,1904770847981857563710861081372694388312362018244461911327218390789525278303724574,3050387024349290319090063025183,36306507388855183975457,301058097577522590191428642,2466271568626570575564973417510,25962742176372263129407868882035756,5665004573425161177170812983153790784528589874,33060024428309432017972,29856974740725743968868964479968312,20203716511738227131250996690035770,362686601186334227162309692,422944692891991435252217909984316606481879626021273055142060762174,3464762922363118809600146602406675687895720077254149852115317430690882,28383337879747938170946463953431083893303431597104395075830298370729321543,301057360662648111432377416,4413800345921791055,85080490189924980418096507144166089808,282916093842033505268507729,295005647204103770776642642,30993304718408160040302345121834067,257528356446190115056559190,227304768017763046341256280,3723878398533872664338930377818,67797524626382444011397843746247812188,459410703171492704633398366,3060342537476944929570284119135,232515751771187366653809670520810158451573695101300120505681648773578085377120,3179184781248305345582339826789,232515751676822616403130703391804901807608136522277677474484489963494687646822,281709381649664939238499432,33832128924828120125821589575050345,223678285904993688700593259,2268149173217337386396398396537,243021246520722781740606587,34481304688683962324103680413312125,253908023169185270478725872963636601983,3783299521305122776650427081857,3723878398533818590357076354183,37634654943364911506573,362693684952237913229599887,227305210955804592599901340,25475914764209097524518883861439647,19797959322906951497886674156922016,37192960029470452229288,37192671700111676974257,36602375751210209682611,304682366351142062699193525,37193104116061560677561,37192095100820371842235,37193104045675905000638,51628377710592321761345521095855703876375355188882365836698816,422941478942343132406230388857108455506243917077731725129496667330,29518339688731844584643,37340443892473248228548,36750039923142027224264,3464721778320771480522722965927160664071706825145412393916133515994313,28383297448057268208642854737460283246246443228154676922690491583609185482,459410703171512495842436299,276876482798848542256014540,295004614078322860752020685,297430878387744801109091534,276871021877967608932836559,459410555597559907776636112,459410703171527889005487315,259946208121428378947200214,513811036672437910421021911,279289021235282238562313432,1267801730861713414372449494233,4209143639198070324804252411098,3723869935610413561351290266843,3723878398533908750318340187357,2990941722028486155076035454174,1267792054142494204109090366689,3464748112821587925411863835950392195435618368326520845459935867446498,4090256657200985375872209495269,9817805478959668766838805465539814,10304553583165017636569135665095911,10304702164990592434862950156379368,20528274684314353165447461222393065,28383108700452198909165074584971174691796069141355258580758702691101975786,3464762924171193771734558960673666303507136665619128779003131839390955,10142205168611741242949953351460076,85080896363065285472934564519535355117,84415876746671973370733302711711671534,170826325554774173964777024070156428527,277154422972770233947747054236986680560,83085512698250258351621328679371318513,236630168396478300087043061359214994674,15603905025985958096615421647519656295001171546432490736359921795370715669863488300275,59819560017913150879960194246011725046,83085512351595613066579389929799951607,14317775398827192630992840816747663542198674683,5575817938813371564616359048522071755047773436,109617440305272269612466644128948348147298585486589,128617809089700860333219428829049656055407378113794,4961077789709088819756410569849516814822457746616255908024007530784003,15416443847322498311695915800864005,37045548195469024044295,20203716508109826863525316784858376,1677068371670753600593998911891938563761423,2783043960411833435905317676304,85075865770822369042751486915555173649,691534862065506381993547226121776928302356,2080014525801965732132583763304575209907477,461828554846755163417290006,232516303749110740497230473253678402426117794335450142173796134188737054909719,146890079366030557442249367263327888664,37340497948865331537177,280504588657422124186739994,430393531643407235837732124,25962752021863695295038106232694045,34536502762275232359710,379621450422038109479052579,28337333719248204768550,1350389322679107626046644106750268573066543,2505892903733876423708277286192,296213834703536110908843316,1065605694123323202886403400936096342299163153603372344,253901135869125508853245243,680641838234351290371258073467804696749372,3783299521305050719057461847358,37340209683300512245056,36601583168240442189123,3763488852275622205095306241348,3763488851832612105955277448518,28337441763843861030216,10304702164988674333771660383987017,276871169560024181851694410,2505885649293406934004113483083,232516303910898401510629074309023034617594646619458719562442180518704133186892,37272306354354142867972021413906551431710042629454,25962752096817538851017276697388367,3050424501787622185336264336721,36601799402618561013076,23319278795876943832406,33059411971728812844377,3819448340680713563,22433835080338885354845,28383000808003759968457114871492506731872487474267334736711531756638184800,5709682301696517132684382194459074923416298850,3179184777706134175465432163683,28337333750038288901478,270825949751560991858009448,23319422911065019688298,2416716485041508486718147175793,2832519253416520878227651765619,2971186667866800910915966477686,696982702843971547809843369277776825296251,84416120086088964778120943507185509757,85080734143406172115689785660422923648,85080896432393562271902303833058977155,3464762924171193771734558960673662315823188924952767199750747770332548,3464762922363339494944341996909657642829922796582486199059611565434249,297422760703314519340656011,2466199027616472814692344636812,17526131376891973987564163433014674,1047160339164967911424179489526426478347129083604588862576479667288088641971636135532055242239]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3618215596040621261429693075705347526499930454172255606651574972693414807837749173956479044149140021233924556697296881675868751313437128200242772775704068791794738593037390486880246436954768588184322517245407850479239263532948122416598858886379957286958295126348066500919194570401026341702650357908607839481545220063279883452986830541821267548131257227439320973382309375598882515295178304529752630358577302578565041033515884774297848526505130006695039711575090119613942911628055215699055070459772329829444480629935271617350871706689043867806826464083094145833992867092980872126190104195987049679393211187061526795981079019655123950793480548186488753553972879373517822535472206246658102749272525547831863605002800926250903502372033935941904629195048900477701762762426107565695456410764314070661690350728735844105924516676141358858504818353625452454102102175783519787201632497100378259338025711777573526494335166672888496702776029149371503646455074747645812323603492652805169845894448490267519276700738129816407062131148675475168290100225221945240769010081030946954662420932288916242508659145838152142621274338202492943701875072975822404344338131653775363194986968384064991941118490184636186071932847375838315493307246022694199315121923977944959697520224118702558938434244702158783335709349005115695517598361659440564552069496968772250707273947768114649982951359253897291957620510785505569284958035129478055417932259227576999945895600957814989729221433448039324406876462507065455594810992078653264479507320806535175145174354154308477491537498099216184272018421790737858401753846634835514271003521813838479379213330503766166950971639722426500016322926018473747439167991948109273104640930490332247781796815740457285638890144345192062700041456631751454299358773321360971757411380549517907456139669549025585679243380021747066891865439812483319094967029998431194383803809271291451595051334559392006659396621645907840027623115706452456546906192604564419927422596123352222603203965640383355638252584332551802343899395779068515460345420081001018150419891056245565007024524565482219135822126770047215835979248776495604209597914784317833184605960923447793212954745589493256526301492192232305640714893095565899798619855672487217191840944860273583908863572381580067020729987453580261759070204735944898696837635652357951605133670372802681617173795053955795473577692316244827250841806353204248761563918482051981114774759370988237907946972189447199026347893825186651819285177141925968327374150813794745054374933207393885040833165088607698519909367193455383343122303765884773529279250151845744705115122776648194692317522058202511808912763820094023277812400485208448198979781771065904979361630054723578321384482914367970976769992332289971538144112278153920669153284625090531101410612074355422339893307242391906326598029177437880714263866139715537544979232437820426895831188127447483457386508472041772679344195073915858344439498012577564066865865569744999611697501528624167052157847488261433738514480901688569248162247654915838574227155074345530929324047955001593406948820905808869344462040751036738632780090831207019988566101544378604718686696147377326924081863574395853892530954222172896827989087367470043320867341992941520397789329416473764019928301710157982464252124190214186125413365260760110669088542380137185514858022846460065940740175172063790525265893971949637890844513625742430395143715705970358001877607741644075779301624479358558548767741792223633940957802796611075449507814296316430564229371728659943485697671768257650285106097383941746453717270674785706308310048002738192523458512906)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1822452069906255648387078727200,232516304045699780551806847027618696216385265272001914222896155318860068955746,46773628196183519885818675544359590358475860649677,10385851605610567035968202602882811,51628990816576145501027852869926909751410797031773032213128957,279289021235262444668561151,23204492943530348321450127889475328,305885241656822690489345793,301050276284162521898821378,4238861446611476676781947234051,3496097423040212474247213229828,85080896392756504340539633194451150616,2079960525695456534581293459226,3763492480380958365525756192539,85080895838114635599865763428180502301,459410260377623521054336811,276871169560024183193872172,1904769037736503897172332165725071641187033783219166043181862814983469581359916928,461828554846766162560100226,17039707665120274088873382851348301961787221891,18601070166536049604659561728075665039814698885,1747775317402283200554601264791981019768711,86176737160,217627899927345770741671817,28383337859994450462853062353153385068101612422481379555914444035557959563,29856974723799454220641849069545357,3723878398533872686337485449103,3109815400085126236027799545744,1047147903898273548499646347136782189287993495375671355158921118718261437677861186674727856034,3783299521305122741461758977956,2466271568626570575566047324069,2139420334093258508216234682278,34805823222997214465552374582716328,10304583293725074879822016734472105,295010370147117773816506283,4209143639198070324807473801132,12549970983939245007619252170093255455480373278652683253184142960991418048500404273202073614559149,1904750943344854154963136152890306373420453758741859299960332854385650398614661040,2080014525801965701904715870424972638726067,3525783811222792113366019254196,3783299521305104727055732287414,1904750941136214439210828181121785514404732923503066509127792909534816988240684983,5405892246433908451130605021375995074967046282723007009800094314801080,5459812139768209730719939051550034336314320571568088154762301535299513,5500252059768935690411939574180563782325241808063940766018947408734138,5338492379766031851643937483658445998283418941528697331132325747238843,5405892246433908451130605021375995074967511802585048762335084772861884,5244132566431004612362602930853877290925688936049805327448463111366589,5298052459765305891951936961027916552272963224894886472410670331865022,5513732033102511010309273081724073597661594860413169299724508755797951,5351972353099607171541270991201955813619771993877925864837887094302656,19489302076080480957100063081004548816042683302793728684528276602631808968084248799169,24832019504936688283700363589322641734905958235275493070113218048790536008913161234370,1904750941136214439210828181121785514583160663163118952875398738417662669474637763,24832019504936688283700363589322641734905958235302742325186161427692735421429068277701,12283033731942030796784525120765155095155645093173868547109670587803782809581965480448806730475464,21371262565424155994553291803239829758581058455583541265864410211804141539035319576521,1904750941136214439210828181121785514583226005353747232358392405184847324924553162,1904750941136214439210828181121785514404727482308752670167844603022828386446878667,11882475035213960606870807886915268771952734799976313306406355385339529623870388487307620792805324,127825671862582220275835735734269271523358724578171626431273049617200174579484035551209421,168167139436072687883373208985420867536,1904750941136214439210828181121785514806168120465499595099737770203424244893951954,56375556011562765330387,430406665797251917004548052,232514647329951308456383284494135747341439208342684954875361447258327091783637,227304768017763045266859990,308303093241988962637883351,28383000808003759968472080648258769716620130873248505307698560317478676443,14848506667860637198618251117602783,3109849250008075445639590815712,3050483746679162977228255045601,28558900526089675608296524681816035,2109703727635435256167126378469,15603719709787868686015104459749690883266241325255206798607407573758803173761360275430,25962752079892577376419072032876519,164842446616102005132628977885848905706,8029215702661428616410987766731988441410578414,232513542619166801661478049453342958350362319392761181042448458272385796351984,7700179565895803602597160531975787409164541011238652618738,3464762926380733582592132225061898165724095315051167184624319169046520,696973396706349789276969820066295390447611,85080896283817785163665322033730824188,2466273990020326920764349261821,1904750941136214439210828181121789168649529765390471465551974251709473525839636478,1822439979614915722181572044799]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 384526403193513907314576619490966336768160211850725115455740855156099796038806086103216657806242208503265560817748018674854247189190823786695338250773718725418250198618822927520273609640219695836840928646645673880935563085484110159431861714787724197094771108816547049681592642035759061439715971552644504639223583134397923478155243182853151130573389770744313326643898318730399528768836219135688768659875965885348818461068789945614969379977463702683682706578122912206074956705934508633645033802314531464097329466318485696120584249557766257870819845582347607118825369877242015244806001568652952068822721302127909386031391696786047636902206358349538187783085614994262505280898459788896049951639902698293830614346151862963452419404886757633516142136231823106244493790276569770614286985732560129563912121047734200834728188040858231023280469135190833372208043479254304674913265183146115125347680484814104140952819079827744277160753562957643988704924992609674691813996551604503342853266829590028712347425476975188605097204621673932982499858073892597867712625814014989516489841897114424432184124556826936280282068670780593413750338364161504286145560805359046927297751870855000419233066216205023812927534033321540051784385388157868440832850131783016422216491321806776894892783562625035711963113707538552573934170814355663959559616692917062705420186575435454386070120211002399709584732080244907874070534526002255535642472649649159161545313174273351779248744993055298800109452336878539923812538692063287774031728338171789215646748487052182359370722335901856282210531815480822526106190637023481295330427902811049906851457935235223274133624370456456971604350338550972857376152045051968828307713372276098449717590226301158262350363441537358840242204760230817286205358050394077811379334567810224773364739893113092922283627791356219566559763602460646550730009618746496558418505134425131398289047272242554399700547706515415959024713888087051290763153976128800420494623302842100462906790429010206403538253811368029580173240102934868166231889595449264479542084362310284452652943187980418884717531872272392066453790727538655440869766475092803290066123091922857999189814662354203628012748674131689855475401170126059845364394446796760005371207173020981692207675814908376698953409993630105905271660962826752311471392634515178256787798676891800252674144427377182710781080403275411364239041708449325406041672232515766616816118641046026466176720398046329011827948336515067754598990341197661346676405654671479716851287749958650767337587022333953200388513106267631219705730272117302953301086688058293793322602792753039038305118982673482090404975332547056933292026549575854183111359160125733213239519410892540051683577366232810655344266772007063911483623808612070045565050778041870254385481003412979434626887769035055910881634245210539030233820442844321494507974753243826443712077875404263434903348184689935761687656151210945970934371539666685413806869845320077667693439400660555073588294254907951404911962486217497554410782368986171423574890633688910912390450851450437124531344973519717336057683257761795038977304853334726128757140755127400169683352682646206387583383846827529065290810492)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [43843357516591981949266091959926422025173172253082176713846378312170153988,162184315222353895374032518914072782862,3549170796561999888,513810151120622790387410963,1904750941136214439210828181121785514583193340240689393920472484938320433831094294,31436566948994058135577,28558900509164714169720502517016606,1904750941136214439210828181121785513601759072438595904127349599735051416127023138,304682955638128525574449191,25962752060549764262578406019606571,33059303885337755953198,3763492480381408787072150284335,1904750941136268364043488590286367666683463069446345976482941834302207223145965620,304685908125993219816990774,304685907621590061551495224,304675872592813963555416122,36749301304219057399870,3464762924773918233758113275565317858069266552379874332041607837395009,20121962888672446874397580663236674,31436548934595548850245,1904778086202236629277800453003075998167926742662164825451043898798504230513813574,299844891680750355571583048,2456268906358843221427883911242,3119763659953011008935938631759,30992789678531565876379096182630480,232513542619166801661747804599189695849188832288883075696556901146414063822930,15603905013320535660733992908052727165109368772699266921545874747334238637419522173017,270825949499359412725262426,4107749086650345566,3464721778320771480522723099758861755768815087607177998343273276778591,4107678717906167905,33059159596418252712034,422944090069449689044004178508926510601916318829271754860037154916,31436548886215157983335,1862084288445315304944275400811,3783299521305122723869572933741,20122368936631224314107737525561460,257528356446190115055904885,297422760919513692418058359,15603719709787868686015104460166547629314061093607380360626613077302726319699950839928,301053965632928879660017787,35126762546024131373180,31731696813386354174077,37339507038180726319230,27747164064665387051135,36750166096499361032320,287751354254497071139170433,305890997725591199973976194,499298908349729660140628099,305890112173789270858410116,301049538270257989645084805,301054999191141112865400966,461828407164722774384027783,221258367852090647583959176,259946060457416992473524361,28383337879747938171012315563589001749305406092063603363880342777733851274,425564321925098646422988939,1257880076069948437562737535116,3464734948785668812153939724033632423259543186617179580497211482712205,422944692891991427213691279379109656189836017719065067572774054030,1257898212318317783456016443537,3464721778320771480526377032230911395063946524321515557217105687095442,10385802025136883935279261779667091,10304672454427731124352693495113876,1904773561638093185148406927539485379285334838159279876042301612939806016997173397,7302192384999163925776390898788502,10304702158946406058651975116925079,10142413171556249846133802480871576,10385851542738455350496855082739865,257528356446190115056691354,253908023169185266345754480522927450267,84415389889574636852173257515528235164,28383000808003759968442144708660029086197643082346881632009855931543103645,83086648671663730686843616574586235039,691528878591938620259518656872487829776544,680645826567266807663659115866879775746209,1257893376615147437720800995503,3464762924773967288592890031001163671906868288587126764946855396911281,1257893374253964196285978585269,3464762922363118752729464139767921865794430166205674646624747851622583,9168609895973645505203130618915003,153191160533924073652543747533680568441823760820778158248708079128099147777890519110330557,81853548186593037870064481060550849173017295071422,3763488853160777663870545045696,212686865177167964631703080961106028737,2268149173217337386396398954690,3783299521305032704646066972868,232140323001611660530690246,1904750941136214439210828181121785513869509581591253256973612022882733068608809161,4468072241212074195,2476177510334555939558418131156,1267801731894731082500184090841,3464762922363290455087034288466190175725053986688610399407701690165466,3179097725453571856390997420251,1904750941136214439210828181121785514583226010006369815393464415881081469402294492,696981374102704114470388257062384223168735,84415795448678549124482317057082796256,25962742176372263075355876454836454,696982702600533162113296851814684260575464,15603942082169274660677958904053280822555823630401261788935192817278923343976904009970,1904770846435327123850634025269020371577652965514489690429421319462746535681599733,3723878398533872721526152505591,276868955662447781113243897,232140323812314550784960780,47201963499688401053673114423396167000550681420350978933436079942862234612858863282996682655525353594048417638703,1219712916790592715958150311037638016411956,3464743176307915961793736835737839494752947686506690941935410736277855,1904773561196340970804077277830621287319648980744359055647010197046171314219657568,10385851615281973592885236000532833,5983413398264979572278101462190435237935450812537210579304,154206675261193696308501428277889608041,3464771153100419100127069603421440785504319752001245446077947833493866,1990845768713845480738013849963,295005647204103772118821228,15603905024176264882650040328010026298567909841838142528062896744439252714896756058482,295005056854223827994552692,259947093583189105867467125,2456305175609279303395256871286,166173459780896683451999504693614684589,299841940598164860685461936,28383000808003759968442144708660029089519171499723643450159601337097136570,7009648574642826795738428336199207497629176478971430989524477504272309156997877310542305070092879702058478018,1372167394649112762597458120581828032473539,3464743176307915961793737371010170769857157996427850208303284349053380,222469359995307095705201093,980108931290323318917021862390945226205638,232516635369972573821513891227282838555400276263690633542466266384603148462536,15603882792095131385358486220388037383621112050505990253667310398277794475009801202126,38633452652435090631855032510973143320788533745553450686791113297553089119245470640535198658090417081475434555897,127827189906174392062976885905533909523961869467534198513269910690009776630874408949656063]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3860412481326745923876383319189547858360192862443685077609186504259221284975428083860930330679045133312976570703267526520672474249677349386693391154816220931801994849514047210131497707191114309451183906851445489302036782090462973427679076938998805103059045435819692721459250992869136497708639103588216902353019073188477431290980793173458797856425585788650284709253229268152201924545279919888871284154983180781514424530844181499011284753992540327108108389497706909134365110801759963313142015752959698574436812274461728985912681510935772954307296743356919944106948394507751053109169394680157580043972380615097919918874052574778287098633170558381912569570844079304381025645065051886372164445441112020562224416615892892028312324594731330529491046430381813760006020884859183711542750641873134935473040291524481170276224681152102192717980753923994739998443495157441533077652388643459015705696543307470639937309741892642155923370240633400901681433844278937117605870615568713988387946976359142045755455463534308767366967574157256201303206368369217291537920107772006066044678624495350781024113860127290163368202023478616069323405946455686186018949948310911094907743082561091204793219718183270932334144011393758420495802978239718657549982280526863750066271330420388156884467128550882951534105094945768486070441406819592740115382081382624377798316857689994153806268360833581467840473802171097330545377021011338731874626265072105337127144228243186422468178017323243504369296172397045177136207365980107555073308937419368811734252428651827995932858292399517126535868105041295154427605810859066489311835575145482180853661156945514217500426754395320559901151743541622634290886986566531856691351592885101125858876204075700066088372977587832963184546486727011674262253616450078201614131395123051338978874543609172600194076530066289941226042406224848968533837215487815236651135748420487074180130060245866785284294808995963206534886109255366350939184346521577021652842427349554415493316813124483973607971270788810885919144502172614239159027891385794402512190836125554366319854946152711053984863957171954074270187928920805299598843314521418557036944861835179871028296662080286372455478511269569723450475488215426097779171282815502406334583101866577210445354074655326679367227065448113433242230931447554689404599683423599935557524083497352230336023481210603052648210231791432200278785719983369631016783094669392041405062553813534454960989039091195549567508937077898794042060509877944122119602286350096091595396181235585657648865000283008129898096824121849417192555938037652722221224691860839159177013324341031548087607531110951199059916735869418432464591269459588598272974629003071472971671950625840450356630641968191600980421303334195834319558928585696871290931394844902673974671713354438819471845055091037440497135809874896469076504521407235255763445620634981204367640841436500384422517512800292168899009631860600423546197370635894114664241587110325420960037015767851516278530840560005645217205448980351700227141168468647425495505551033451217594930234393618871534196761237180445054671624822546606235414635756781040065912764486452667491320778223033377554961850878301148092249910891939259265813291074547562276433822999815388355253806102477431810941569257592292830864699511949562562478091037040742831949955038936597606667511806376281269106007465999770736993556068106230731469076340926646227175123889392888442316783201600132088597216)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2297839181240535336194228267551,422942282264149897679899516081279235199334434388023796620827306611,2416686261896018120986900146804,2416680216823981986503558212213,85080734143396498348309954738367801975,2297893584083135722607916264057,28383000808003759968475073803612023419090433629014047326131765304649591426,163514354633383330987262670050824366726,1904773560864989729836416766222205916842942384376516682294416634631368758965578375,28383337869873905706085888879909006474824669425606626714055366449349012158,85080734054267234994841383487504132799,2109692848188682590625582426817,14185336058316191789452940663879317146713979146335591529843317065797626160118808623975246942382789,2139382855178826843498389613255,299841940597955952402443006,1822441189131085194763027262208,28383324380021116887533166846522904556798088127409166746263515413557291812,422939670205172299868496439468102310064703263021204738762045926185,2069125490060475883376072430736828223793962,232516303964826522367716894076957681785031554307177181136429797122527053753135,232513542619166801661478049453342958236019467927866559310498577561715810118452,256320611199975067870866232,270827721035500162018749246,116928695452726765708224000588801515248752649874243,301049538378344382580566854,24340010752750362510993420037794733,1938410545323262848902126572510722506501038,422944692671216286165312829024417746943238217692514470810080259068,301050276302181319259106303]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20492638488005318415740771082427536271633270137178889909694189605205237726950030800407392395157783375513263372931029921378576376855092415369767681275792094931961040359561344144373509621315592941722458409455143168053738214117146277019979007229500058636729875943914451450778936055106297749956106623908199354130619031038645488952796184498018904137165629595215013120092075352686025848686433577155141637142569774736325085616928581594767385299366968759530902394062167548778379803942477547112135258881531572534731521150607482850573633454625463366927880949148453556692869117092864239210417513339782749760503940114784772119539987950970382406458184462193689269315960273347448265068555669228907603014149268861849951915419640842481183223944739415683616471463001507310967049465353294658295495378838427161180196211219740566638581527452615897578241926535398101918688233698093221446984648295684859894097925445717769691551893061064691130130601670727023648738181067491218552948860509502259290341514157532473868474824348669966255497716067156013885357128280539144951134420333885963978288222171495256029317754966079212294995078475742658208957281247461482405836289673749582631156568709476261054121843735203984342714715612489914304366509079616104840862251618293078011847967286078747585281913329652722262749883112821594810238881407073570015974447496567814494946651803850800726228261191081243903720218390194402025788464316740215169468769136829451092789952023626004740445909989688556436555832164965494675262876404637106667148003447733659801236967900285681662517646415850936803955562069926621065490913902047569632457111546768262336102541306118206188697234199012359443341568593115732549373839750371499128089778142084413334466324003208841971169991687876302606223155542434530373165212737218979126742082861637768991577685576352880457901889659982014892974813561431450025892845963571284914940316588986914734904428514932464035613739147318068818268432083499479460908670832389535970853240426670113273952624064816654926567938953325468650469986266275548060559042848704121115636961212520570502394949221311530273799827675833117932644021503062751100463251637517732527261670482626039638626308335084887032901871006497692775110194355864485988315682746682066729049199843712357130896612621642476661101021664804143863164633631362810540448506806563008422474479758674806628614434279305839047290648949507889052363601905216747745930280215053909488062907379966030856316517560781266893876636688605842213310950876534303325425301621863413669999927070319039707600200487248688408662132495358277193897403124551817053219178817960872378131944903625105284773100461779202209270591746875821232891664119476488553526935504154444920911420855847264038476955135713216649884762676178580905157279910320711142658884697334309800166390101909116388366176010271172190853802196184580794006282871098594176017505890964118601373273676735783052675036247735025984793726011451569401476678767187332541)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2416744297419774144175472290819,28383337879748340028158953136948764111078354244097624710871205126201420806,257528356446190116398083080,299847253584717273750088715,20122052021563315725603499058965529,51628377710592321761291069271008325277622427678228722323041356,301049538378357579942177869,85080896363065285325252525538802052193,2416739461273719729719708134509,609280842778633339581025360485374832137753432613792986738738754093622689229412014729571903750155098336370,305885389230755488955804787,2080014525801965721247528984259043729517684,168167139000263391359748757015391906938,17039478995369703277633757246130580112525831291,1499386304254044341713851862405036797015971561276896909747182828925047454217955695691370278015,2297839181092961383599183146180,2545510602617765359977329208518,1257883703437594990024479649090,29856974723800339592255804840258886,18824027328157957710540156440849735,3464762925577264560461175451832775489502088985795164585478180025150936,3464762922362603816266608695318015838666616802464254228257549157936606,1047147903898273548499646347136782189288005474939930803756858527658339714337345665485462777325,2505813108873713047891819998702,19797929612346304102956218670296561,232516856225860607633227052757596851715386317829282035612249320608884598255091,19797533471533437417163889928318452,3464767863899134238512291334667624998846300960595196269186263958171133,1377625205286306131286475631783735341362687]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 26253052717447160719533029514532103974740669133634763240905145898967512351619152905446231427191829862858620514472065682868057671868869276351348310918724287367281835503205959243602360310959566015034557491119472275702110104507822636300872466683880352428844453179380540343917133871027498564865518384316090018641555265256634613416016935038604900109396054697815204718314308607579173696674550429436882255885426488493056341431343368220085542829971336912913294934731071856068576503790561749074175889596874715679608529628583101042547705916950228606513727216336659084925417602879078889792385893151943276816654453951233559592559637417763098059647773785210730716496385004182527922125247535341379874538723323786445582957095157339827018361326768985465193521382729617730486363452320256665753587999496028886864361819535005579287793585622362151082798260897559334474374279453060044866391878591060757069166429031139765095194786372917646402673851472711321058592113554249156267562983588205414526499331792059502966285122645906988836764869565596491375387822216539599889824177922088919425637990082571913253845430977828212721621498106207328070833969661320346558940662165975051715214776233794648136731053631244712931517685941936119763293242575585442124939450742043669478676615243910042727611756095795988883627638028026346383931616162688547794323222295320080225746000970711806005014741237932145945873347697526763850782272309365964043482683646629664315260868693995129586922726851291736217435449020572989734980095462658346069882231058587611219345199976524645455161743856396076073014974279395756810135071416611685513848989589359816466629235553478252876046652698234982360998376947553916504403503645435099185690048055581891412773562024294979757643083525128373404446839944306115061767405294546545183382099302566539289516860364658839751790744088542982744612308445630601171711121546229301866991855861817608808985631329232686463485862857083737195618571324002705469604377042005482418418752891984659720538976849046825623554203044179365871758474476582122327354414032745146719952563536866911672246972999706927231232232793733091185205718604625677258475465753560483930117692989254847676491464384327073479645894869798678337531845188437830897499815106706516195019225244310382611834554161933804007154580765857079328799476367764280321104625056749309007071358963356954258601652100945445059023133425802802010464077973194882075446428777836873709733273735076158354575480486975285554853913827250924469570807576689791976884945286073100360493046665009725183049769167402446780090036383946888172181550474819287636473205303386590269118514840217254832023964943523477365060203350470198953551733706294717688348959091168645274953089505915952748301347000348984295984327339936058424426769971560434095386111250982654980180337095439674915285947110465755568550746477479048904331334871414145252825499389790870292000071638084207825639182302)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28337441623105835806267,3783299521305122776650426035773,33507798548936882687172607150042692,2080014525801965701908995551081076813114950,5709682303027043301730011855023843929941487177,1306838495002627783661404677102453683695180,232516745636149505953958765621479605813045107962977609143626028907999899430477,232515751676822616403130718357581668076054018359875113410821509784510278151775,6302292201000039277501351229371133454969158790693132709571,3464721778320771480522722965927160664315075927301907766701393621561028,3819448341754457800,5709671416650001182430174320750046927195123401,2060145021258005580073203576523,25475964284228668315058909844975308,304677643984518454491655886,301058836564314606005333711,15603905024175381310803387665560394402442275537102396639705317511929094010511780228816,3179184781838330948760569818833,280497946928776286155484882,297423793991242609478184659,20284846164660682256897749648846548,270822702007711314342686422,1742394607749188349428592042652660005351130,37192094951268534365916,85080734143383199721626390246577942238,29856974723799454148540266781781728,425574948528828354851745505,232137076788919857973079779,256320610803686895212605157,299844891680778949317242598,270825063190952745406738154,19797890041791246993900453969014507,85080896313541645766305691673683799789,305889668929454577869041390,3464757989264631602636632488307342308055407315045118240707240868982511,28558900509164714061609924083756785,12489680591534613516787882594708682994537508600,2971186667128732985183248461562,2466271569954772120498770587387,14686138447473002321983193708703485,1822468994867730253194719407874,211586961295182409473634051,3723878399419406447471489756932,166173459780907564964967657078699667209,253901431413351854534930187,2495990595001978371718526414605,83086648750900355681845256570205646607,15603719709787868686015104459774228775237210537608085266705346055580525525158267662097,10973262587139491819096032550400008889999765266,3060294170850177880286506004243,18824057038719933631408865756589844,84415795537810231953065727845861961496,257527913670269359289577241,26043881735236867899202532417646364,139589106786703696847567753974044715913212433772318,167502525477800362327216089487285268256,2337507670653596796545680420643,85080896155065975120181635654026571558,2416735833167969238120587767592,379621450331966111025311532,18422353867429172723648597384252500375158009645,2416744297419774144179230388014,3464769506993014774124155708152729458963557167031756675984520337698608,422939670205172299868496455801655354411800626439468438828576124730,25962682755250377431154673724075835,46773449806549502104435078530350984275945426693948,221258367852090620199022407,85080896155033330728815108903802220402,1812548548557297415460753747913,83086567542028948170751430060726693837,6302292201000039277501351066814743762772386418974662045646,3464769504380833101090411315233868055253310130913007560163335717761017,43391814847837018226182862974295992268566467865348820871393279]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 40434815588481484419235654341197416220951686253660309047978895628682700070269613098094642559049693403482440906702893340542535101445318624223720001687913321804388023742878425973950463340944568833025098961015525123490857389894451304293449311277154611726383954982746733685328988208669184413677179621235485915223194682380906974834955324269966382032095763625154230695888639484188426211566373437947667036369712838511842932257814686615637570458593063392301646695524875978232937458116249052535396150863611957109307867869539103935445761275147101590532515612235750071675251923724033874768449711283196678981006548350812463763615762379822220025055525095596687075909449784598455950193353151975999616883009143706388809045928778267867598152734541083783554048123780812890948603800699389586325343777074703796117567979254561801676315948334222599987981441883719830549249585021623080803270651059487340939201572692429213970971431915453108541006170292077279384830906672805924182228307472462749000260790461614459878866789228309686098694044316423056200092975688990706459985832968394386131229776953955642342570233524232295375836076716228225884767045990135977265644200715446369549420495388656235031665153084364192080152052997471166043896632976722322583410801707592333309727229846079000513505779306080551631578704207700516315307378871146730578693452290337158321710112043305122599608477645541180091470761101016134897357050900001279279054891045702537925981931005476879945026791033066327823906042714520998304994902939005153620870616361874277608662228799680649688525766873626819038858891429382083950800901820903260227438816491713460715581182202637768395868555793771945871885874703762564245886812305096361560320739834153457109932646594751511415064556955500743282650935827515572164160846465671660166462833815480266363761812195980778459877606455450099224895722782819173699446607118398386621162185573523334615688945574634120108954490751127535570707531678894880823776216880617371910720738012688070645136290273240512347611927757512008346612101612732757425782857549733066743076582927099781670389191169590988619784347882604321657824902837416280875274701878858334147349717011369004943238489536450526630257394155786601775240621825168639415434249553281619567187802104492612317200994232545645501671218582448986435048125364536908077505603974535462136392774284870718444943732685332397044595163790221257319834359607629224851533130731392959565783258793695367551425192672638217249227396813116186189038197905437986964426339664280223392092726482314219679519345408997091818678633965768611983903187971545360502201451680605573561710090014378209759398013492251029362632087134203637316198052872351125461560528858311255806719883607931382893649250364531593559901174794420146562442312845964420725353432986186612274892284203840570932706077608409764762481392304325998867591636562618157039505586867246071137286543782807129117618456774551546634364170992759864682839004203191144133809868806717099536799562440232423815280107027958140791028717002284255936703979611332276764682256930627467899016418632353142606890515627732351083405991533008309048309872968974948040455534532)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [212686865177167964631703080961911337188,769322778442387607116864143898282969164622051942838684,47373544903592504144298,10385851559664302376918987954467296,3109852876785516261938224771554,6302292201000039277501351066814743762772746737732520522237,37192960029470448071166,27451890063096927400447]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 71972781356165167415707786894932650110565068301361252858242064286481872732252871337334187935293909319761012298676494343431116436773088844471077921555552555953702225927822582740260668160318861804504197540546674110837734500316380327708668990872926648668873687334648168138473509827433585171623436480931244039228273241023561461369096226642831753156812532333641487664648846093594184533396458308660200272578751204342408890891117778129784673943653577515905785266601587233310038609568921717719263947600658371501275649806803210806094963817800509279557621679806833944494143351301173067562273145388035951111183349793293254663798066466826969047564788582376051289509440531594153338701519479000000542250530643638797815353320519424571023911555992840266126805755336852914025758518232551490333597184675181959570454584468906074722623341025257270393818639306501308773418380460583580500470021014719575312949659616636551534982911706970419362212874769956410429815911381917193614937338733326049947084167203841404515897922129734935591563431904119846718667797338067268362969434841799590593357710510303317913809395538286874988330914775434724555948629457026828001788922797990990623162573997491447355519858069693321928354694336078174293498816931877474145329630654086265923046234405437654318467079188375107479238948362796649771111650960680448158366989111595600756486023507721443630613907391552144532939161791319646032240658560459250542013543203281674864217182712237916372848338786764378219962922562487258835208466227954791856088038823769278308684985845084089905255006541730324248208774669520929720605594627233619684627088381825060343056110802384838888412993738271226991301515001880817778363948453381133559020061270293748490252341906097432302861736696172575234427212144537095732281776378528769177213131887535299290026383547836786053463353326090287659998375391731232421775482758965790935141592761447420028199671875602033726758584507030193659381281507375453437166169275334834372221286532375879023234464724117331123821625688547069550773267026840612422327864589674973110254825430298614919467656239479666081477984568869478436072091499354046257539362122703046017186312589356141530795545827400151177733389440345624941181117343396845259683013911521663673894219666360007117578496288922680389949268214393256397494749085953068167518051773489319160170307925095166049372752872430220881990001405073400667495685654870239695077440015041678969853541943955738270909902906918920382431686645647408685434385353622632776940247668883714402758864186755558016914091536975819575315025796706519136084872231265604280205718182619162697456183360574787654288503252681059698983621051892234060647159916588227707256107810609109331493747011164606530897872148573541261374111070415826037761096352052872054356516140041891240149350399468420987992121824683668721351440033764556077502342585104908334168081481528)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [290170534095339424681734656,304677644146914154834735617,167502525477800362327216208232658153987,659898955863514215225903933273436898799688266933960816625988022789,666480974092799039394523810003666300819619210396495136079382458886,673062992322083863563143686733895702839550153859029455532776894983,653316937634229391057284056543207496779757323471426497172593586696,35273525729731376755211,282916093842033504995947021,232513542619166801661478049453342958236006838395786263743394906030065580683790,5351972353099607171541270991201955813619772003550070399639450477572623,232513542619166801661478049453342958236024118846588532345411623887052376551952,34978377824552023929361,2495990595001978371716375032338,1306838495002627783660961901197088123171347,10973262587139491819096032550291913697477964310,232513542619166801661478049453342958203339730522289539078045605436407643517463,167502525477800362327216087286110663192,769322778442387607116864143898282969524940809801314936,22828642209828905179314668497910887862796842251823433322884518188178025447256983646849,2466273990020272877568820818562,696969406425897053925368457537443566367364,3109777922941762106782305301125,28383000808003759968442144708660029089521362178241129187022529381047349894,232513542619166801661478049453342958323139729227601515451916961871662843835015,659898955863514215225903933273436898799740256795312817592367067786,651671433076908185015129087360650146274831413760791244745066427019,640152901175659742720044303082748692739952262701356185701626163853,28383000808003759968442144708660029092180142727978700616689095454400590478,232513542619166801661478049453343315173182507235634405271483166548633842266768,81960142549409504091917568060466107469977273664330119205106322,183031465589136344146497921955066250192458109455911333853082782983457286319350838301176468,318456628403427541174788650918600406625584638947003204611903238894752315224726,28383000808003759968442144708660029092181116422321605869330676713983849111,28383000808003759968442144708660029089521281157557156139234709408888009369,1450497440822016675643409165883211520013761572262733557910932053854642421538307642985841570458,1904750941136214439210828181121785514404754706891786079645466269037798333203231388,2282726176588596010991092734540709382918831122231157991994138594357090855015985825,22342597011537020530013022756651592210173183102561487402724963857606418177545301406371,9078992050567766123727341897567731620933911690321460168640889024941537732275323755561297692373669,3464721778320771480522722742756351206243308444627050603086015059079846,28383000808003759968442144708660029092181116491651085248492086108383097511,232513542619166801661478049453708958256799138588091209825041226009613733704361,1742413216940832195155386025127122006192813,287758586387105632583103150,232513542619166801661478049453342958323144383067218269306041449713873906184879,3109777922941762106782305399472,84415795537810231953065727845861864117,696978715159895061379691312425173833921211,79549735483021018678604624921954363558939824284416969368941245,3109834742898240070094595470015,30586943388243852857990029369291456,10304583307029900516083011270193858,10385792149422749001145461331374887,35340406017346007363146472737690492993392627949144740791020088504446104399,1257883702847407281449993221071,51628377770457621212701550242522569541330999285605121307980753,301050276248127121098683347,22828264234593452797742888233357471936834141667809822939974408436375299861009009882072,310726995665383608748127195,301057655846588688633410525,24340129601038763005572956227253214,3050356800613450082207563690976,301049538270257990450394081,1377629194755591236724185251129220162794467,290413231791265025095642552986808848620094431889357818674646845422512496227300,232513542619166801661478049453708958235021067105151148163385251133980299539431,25962752021863400093065534578930664,28383000808003759968442144708660029088857072827660185087298531933316264938,28383000808003759968442144708660029092179006744664125080881176279508988908,127827493537130696695003727861045399758224078113560500915330406858304937937261647805821936,3783299521305050683868794794993,24339961177118580614623372737950706,422940876193427025596837234670820299132798885400486255299665343475,422940876193427025596837234670820299132781960439011650491219457012,422940876193427025596837234670820299192232096544380654786570367989,422940876193427025596837234670820299132786796142290109007918281718,422940876193427025596837234670820299132803721103764713816364168183,34093276356190658507768,34093528557769791255545,36750202129710532735994,3464762924773967288592890031001163671906798934930707112900360853009403,422943085904922288384754286327897348589066843176646263923786658812,33797732176031713473533,302267762221753456221336574,276876482906941517497283583]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6381951243128941033096179914575256534147835585365707852830076798809668264917468574165190758519560477862424148895017383248377386892271851764215754635051611437233984294429383422174036637028551058808473191920132739016319017885221438854621445573299355692827047131190084056326361263542610070847801509023667741021012710300274889299625082038827809706717256333286799590277055842652691034655206845082387783616020516227221061759407131899575194312082295956994539491299739621248823147523896141714728198558027956500901489756567746780137762699266071483031756443774481419987963641327948286469027045757213963450816310886351292257326469790875210462241972124987058130789668847326204792415178756452424678273569334867367440958929272957171120244699975970786314634623714385830330760456992923648467860619957322800445050386398406686122677218056161706861439907546651595531715827114121145562437079329164043551816923840663437897798161195617614063914706480729084332087182139193307387722085769716822813364947789483229331934456392915853454084500206654102134620773983287228834007293817264749002099473602004847046743529432893626044921993973564932701169526389485983426749762537584615150679552941430113425881383197964770336094129226499845683127329237627851147640909265175972445289102328601965976608557204756716994293943602326219616514697285133268964399111800257489563422791332719130105635226114625863657830831974798103331674894572759498982508832353393499328137417748151474044680242314173547181104813183188438956728351120594704263119727230644114623626080248702309865499845259022049750861519966025925806564565073211309288420671624022420987473469310747965589637528456634276085729744419033074250632729417698764508112295522866524871311432947259611954425315333574431662476200235382384981960319233417175644450517276447516430337253406260881399597902589448067486821876273422062348573248357129222260045281825825226880478652332323141091577376410446356390262437949254187165195188821554878784745594539642919704227687284094991446804829433163297203314648892807397538080600547228499685722332528681449642704314342357961384818337980500488059937096481024760826901111250995102910083811194883900899768921365042348355213423178112928282170425993323660107184941401289030564357927564171721995881357261033768036333278049926664224988791330745800350242851580741046992042514121245555879733634838131911136982789995935000749200332599608186220865442994268212589639761096655184135946392138432347440564650460697658079837423777197228621756138487597372659387350052139454011778262578166961672123662502597314475562078038987258180488619226340787686951013027942885724039953536768166070106893023308568154335722308828701734661964500900081651673175594821635214777721078024751282048180067846429137595074880384600213025746318307856672955135194637393871325861136717163157719371044265366074961919243432398550595062878130445975954097081652486811969343389211913895015149804104557586481574945859373115557428233194406802890511919958172303939648388079255188795150818162779114088969165176539069921654068339248978796269888772283526779903118155460762606126473560890848069969455317820908135045777183568360551942038126147157366650642303205964002751574914547504000318969855862228644825857154943540527178)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [301058836402119036642309120,379611415068972046080717825,1901698369407083391372673168387,4090307440055771812398194144260,3486192698523052831414101718021,10385851606819492837555239128577030,85079273245348761317871070309357368328,85080409565416877609771543265702491145,2727367799259890201417605316974070948718548716916760223646544434471321394237158410,2786699488504505026771810119373887678564067657693290200547426536588764582922466315,1904750941136214439210828181124783785504415345602594165315372378451499549411259406,232513542619166801661478049453342958323141724205410130630219861323299336369167,301058836456188620181386256,301057655846588686485730321,3050430545678850488929169847315,109625290238385477457649492281969434623558860059953,26043228021892487421968038851884339,696973394109864600422990007352034413655350,3763488851832612033385630971191,422939670205172299868496455802985474972263434081939708065139144040,10304583255039596334212659381974382,10142323978210678118726260724512112,30505942512520507894598563736073585,1904777179367778405836332786296828860379759656880643651115501311827993440669677031,1904777179367778359761401663232092680383828363780651520033116895776938083105388013,28383324380021116887533166846522904555467967497627763599917168491167495662,15603905010605995961145182682938699867284896903800720536738887176416381808737462269439]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6285750929358261937001260091355469837544441781230485490272642826213759137190342452920860770487721372192996979210199974243848598390928078428118562196908700470525711723981009186415977776693719455129488802677535719927158683491574613100581405136956563305101194781893923864673014730388439381364852881634884670389346496854264794949741151667515125527798775634211292557027797842004872910162230301735356377804440312181540670139470152874871453700386574297826046131088542367255071788544765789585929099146264273282084419513305787114191518419878621717210216223494008078964265405571925099983070638885260949034284095067744452737785458665691033241364879237342284823733640408441338681901293719393055639420100594830661209963063146419393549800487264882947106360362312189450999352960751679671459160969586345945493510724739992818079698387853052055811263820581236388709773269094352697893174028140006368831574930871569366941639843317212500828071147085913693212462431658860539328774206966099398115749866670135267876142116190218096543512834575798726181948794431905022371730563542951167254130165465738901420650613952014855831171589853281668104865213538924927656854837915893586232486723861302289082804415458416888419018018275925291888780118114900039582013991838960850052209113617665352765047009878988941950885528975629208285283574660252456104816532569437486693574998396841746066020958208666534296937778072460472562580597557518462778368502308259858483295238147757886851741990698353012767803426012509108164681509063726035819998844370648707707934554431134059126735775735947323850323502080747616795496950568207857035610203202663318547540584978974292580621848214520662075905265754618444009077903788513664072848054678149695336258938967867486475777587370753535205776978776175756072449878088059058040659689378238483673900984655862773235085526386963889408205129392218833588171825530821719448232128366704920256812964827611615459017369995799477929166725558456848851403010327026264612972015855086120552846317130864229011521716847794776623117803969811469112885496126079074506287804687206480914970170309251257069853919908448788677188982040031784000187128622447736036022365480477762349096608272634521202303054523603503384940153973122903795405268575694727717375714135456067970801683600247490378662252701796917984048647646069669674035521372881250188842062421011464833504503127905603020640190368612482790513508134361784655761932969766363685366817450211478009071307898066760686604030389222940479974915686421866615632340102432767560570490120870265559058806943594732372756115170428431371828270180097641130827979526083857321366518833394715518154533099774190796491399357472540988213251320036249219816241159255405552638731971087397077472839008563840315975727732435634844507652570015166230880822598980987944211585580812355821684025945042778537006867686430272583939703216080158272183970953007414762270245404850673781305428490)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28383000808003759968442144708660029086198454378734655361783427440237852259,301058541290275639657805415,1257864355311818869322107762366,25962603507745050016952017342150437,165506330457177641579229992759609931576,4120019211990746222415688185657,10304662544862787635142154567595838,463037331867347935726843749,51628377710592321761291071264850507130346756157161674661705586,308312833212951669333342067,3783299521305122719464814524278,51628377710592321761356410132003069713885508700505117258168186,51628524925955447460551420247902868546481287209116921161332605,232513542619166801661478049453342958323147041117561647064753848855650806347646,15603927238160466874078605934476451021363653575584338625260250955464923250262279468932,3464721778320771480522722832122676843355818315819424863789972066678663,51628990873446097569692539501761001812822693371232251312093065,310730390442896875689916324,51628377710592321761356410132246458625502551286748596749481893,6302361055265801680877153720628446372425394567670979114919,1904777180251269344680237614095150074105242702177933746839014267716998151403747241,1812561849104189969186604660650,232513542619166801661478049453342958236006837746699631570824787725824922105772,9078992050567766123727341897567731620933911690324017974944846800517789405510807394346037370468297,28383068260533001946484615588707311304191333785276625345064818621975640010,51628623005671524557481647673275794983387501272627288892258251,3464762923568592079976552351654958592714618511671843762460827149678540,3464754694839817216223439377798146856173187906634228217515981071988688,422939670744652637717371909266398208604821513628888465869911635921,3464754694839817216223439422410534265317474207506119124840405531899860,3169280050826692269940902639574,104451936697752279013338838272471154912262600137460753912001117817441145218602184560100206918820083684,422945496238413913439557941699463757092351517212550638692619007974,3464769506993014774124156243403283325900850142817773148567773230938087,422945496802372281978768560057336576379129341811902802007006918632,29856974723799011426673701659523050,23192514651885776998540287340886881731829637562511532633468540851370053398949757466603,422939670205172299869031711799375305132183274408031336585956702193,422940876193385118498620783075302339724287182366062555231667107826,5890280121510672350399201544069457233514723301954237138484130653486430801098466698437503349744351015236220927]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2580643046078681439640252058284067533386659866858749860947080448976169462146859964563546064893789988093053685488015789633974517735890665768803830384511873999591377572104281675793631788586693320017786930654475546967291340567564488979962960322018968788978563916934067538474833972767527089887618141301587665078877819340411662911018179539762970471284148258697610579029670110811835256853103812200606814052243153144910975135154484209115876502893275223535471697236415482124166009879915714825687434789624018078738003542206407242104474537292632762948682520843848270575887211904292739135370831436480817833977299335247155540908686605977647423829372168708572783458005510796603411159678371614791412890676862992896547447434265638199617963937405121226535597124092440979807381067944560034909322869914004961131853778825661201463337391160450066277095806687407838898345619382520897558672365244374915245602129754071936299558904248058609670677986401108853717793526339438039496098369312630415255770427597923498698494727184101606793021098454194329217824366692070143318057102932966840345587804043894836069677781308822961813176609881004351959897013881089876923463747382472098349239284151260327081469810997625100988661290010138554864437874424382605256477063224052807241620839603030515555150950678275754690051200671154028109099260329894548690697643530316457519794961486346077390315148032273696242219919384778708405648954671826432545399886390818223876864944755910636762316347348583626989575820612912636873051905739495720813389056959279700048431898301663437591845959094033870622717521986323582421896733712285928532903997637250349773006995861939056316678170313744579701065573880115300263841835537100001282754856261183126531841118065960442435055249294546705262820465148929739974403174687514752536497721785876642790266063711520987989927731066519752474411462227494770456769629438243106579384698078463076781103495085609222095255378825201533463167074484533858319523808119060266341190178063394028978110430028191918678415543205863673101879979254420133897016068318504147722005233714924009936938411508421659911648033927896312367388222202490357241399869300285222670977260125541949704124616554446097568033151833550331376401715693745477069367119718721273831030180320168989113669587619715199612327505256849972729985717721726118685693619081080681446758561168631432785420196623844182218615514453447802884319419863042095752288109595995137443214384137449134473889437382274901307003815475450983905709973200911032997852181387141755974559398394865925192094565730227744980476445573720904432811876560312529901118075229291103773469179427844697991642669517140243697928371114494859166165146877270001070813320548842190799473237026717334973762890772597327933054880496925184819805923426667240105359763466847031754279117875366502859391063954748701441837215348933678795330020954118753501549752863763696412570207805332802735285554203286401554532502435727525169648962683671137916566028316234924105257097844414365)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [422945496459108248794452601092862482783637348605485198993186371602,232515420433442826970466817858836700729683142479507027529925274816629573957768,422941679662470113757141813432605458165950218342532171548270540937,51628377710592321761291069271008572868048136393486570875533467,85080896392775852466333774888106899615,422943688334938625027275320118473421059261985121656482518143350948,6899547187020085208041773691004946767518503035821784586503223432204773294447771977093270121024391345833392326,156175099952382793505476041022561493482428690334835599296194829087648087625099947117000905,2971186667128732985179490138393,51628868204948562625399818685623211505605733025095888336599322,51629088884306447224176106609658753213334292974559344949737759,3109849254287756101743765600544,422945496630732771901225494885048668448170488398280198109904779553,8578337507392449790968305861278425710512238781875363702212802817295877702585436098228853106686271,70272906270594309401060170758099105353362967941753517730194730057224360667027778922054360027156691269,3109815400085126236027799714131,51629088884306447224176098633317173325262203956130129619204480,28383068260527779030023884034163520808022760052843776698394457180745251202,3464721778320771480522722742756351206243239119984850621790620708419972,3644650234838872595242509941126,183030554718511272181866682422489843385741273827078264604551790197510885394260297064921481,51628377710592321761291067941374681286119327980816472830917023,422944692818431650387718136748733626340950629764346481150023448994,422944692818446618722112270523696138930086101755963042297145473443,297428516934256602317961637,1222349411472554233981343248781361165902422358240764394244848849750411668883660967942248118695,3464721778320771480526011879894387468399631211931998866585030076152236,232513542619166801862688646861039013265111370416036009099540080214945299708336,159656362607251300000563716759589239339182619293795532174023199230182307464888309690874300,1272149491666300455630629935343632341795548090330331585,3119708038295532744567067097539,15879459185294083261562702769874759899877095877,515094554819248083516266645208390054361207510758205788651310430662,276875449727126210991503815,51628475886090100868632755294506065605118419385744998687586760,2416716484893934514337261468105,1904774467368069767167673880177366697623939022199716420423818816242411223714642386,28383391802932281586946293988114666188337196123462861718375563788289325523,422944692818431650386781472781293137831451379335358519973516687828,304672625551501635699554773,51628990831541923248561756589882398252181538265811475607337431,299841940706200689240062425,36601799290461665933787,422943688334938625027275314672625348653953599079903642174495144412,1904778086202250097731396016190233774717057029177736127446404658315934855035369954,297423793991242603572083172,28383337859999271939050855396021936660116659324141521373931170675773684204,28383000844207672591828355614587409384199744276428955440486042492267149805,28383162633512583462580806353935295420663851956973712363247882668388661744,422939670720108761628305321323803946282848837758654491120815585778,232515751609412874498027074836805091626759714039643362006573282073376443349495,1399409924938080167488070440100663796709881,7133802969120094714,6302292201000039277507998180646448227096600975203487726076,1699047660625568647247884267850180975580825660517505807164883716213924079569778937864496396799]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1970578771985075441879532564048714950022934913928549615177450274538105000256206405348107265868965968567379402190368808073696879399300578952279548110908686457987567176133678854950382047137910032643493249346797275787646520064226486817851495435253228367526767906530638777086398003274352093107075773624064561220852118782849762313056123588962539369473170032428387139985276138408249935961229162844998889149643242033192118726732802353780954999545054418807046839854547272215934383959083119498224547991206170099217234792016904220406836109246075959737818173301600094596679718305076605825529596215970698120486362501407358672329402333305601057536026458151838347861353026273914218953736120802052951578245469326642768284013864801114113283810724657208591735205136514946982202697718182053959522606596467122537105802191416448834761919609956112551509627373819974225222993950929433694398613874178402062451706826464590532554105212379647941837192052070644943551794885505514494749732363524128245028021362205099695756848727831274247069477641812278841218273577883512163356229293382335733373424211152542785650507064692756056104043940936689361275962885479568494907474642867782111336634683792204079291174599079217361858939571633194141973509582348883262535659107219158083845294747437376702851098502994530471962959080513542140346356953201303395484457675171985380816672599301431208404280121373831155002906979321337696037058580616908182520832579419580668476508811583898839239133874707001165428445497929690903906955748614883760669701654749097087669053841177855174901022033662971650334611384061868768734567553509328412755734090472124445738446288821724964659304763973574663564520337787779871372596166004432528481856505553586308391353399215266407427289398538755983642876289019123357914351673744495931344666988943791201095653641532497576159524060669096903234872789719424513054876944016855119472863156721430703649494491001960982426821427967924955420115447706003380645500889845772925931818114887332194303984356592966892974509298065686318006281509263746261414455959869348712457997916317957405012785516551429718479596985631312922962510349394387825160097083378789957020427427054088968671162031050333444240062075475787158888816593414070851726124744682099506538698194000719383195325943319582313397380697279749492994148086073457814756555114401065336260732714603809139155546790176782732563798519393938597191415419034085059968075771093166827116209361965091844382920422509761325278016413941870447262476988389621069212030411139227762929017910584568569448553173059499242623976399659168824682022567587015227994072381275936842203216810554405882564608356794799644882452361657076611634454115203392961570327567916025920834980290838358528499187657752365382290189474937140698277318050712397595495339696616870504639313797132957232478492962661166224418685009152325507916479195930375261015537108636860665049158143649085747487402453078870049042048159974980071964830872234281668309730488815194386061087185528009844156316741968461)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [19489302076080480957100063081004548816042504896847426155846478776390613083441742002689,232513542619166801661478049453342958252340392007991309989636887186790454835715,11151712112846476792593413095096084874974018052,51628377710592321761291071264850576475540695071905764982667781,3464721782539130975259077727589606954308346222629338896941761407760902,3464762922363118752728002548927604186497566325500865226074858502502922,232516303830007037151340774515690792378506623953929430913942832569004957383180,28383297420079471565410234375430073951375907451454554166559122628623481359,68697714047903646891481162340115259156244784036372,25680714168521618995734,51628377710592321761291067941374681299424595546301698220505624,51629088965133334578000192730140310714507981648744362502535705,34805823226624287072301441459665434,51628377710592321761291067941374681286118442284888357839059483,2831117511216525512517124919541855680154985054017520984264381879410510521517226716,51628990804591831807289171675449015593546542131864660643953655,159656362607251300000563716759589263901017276799489045074390573342549137623751490987277310,51628500406018754722854497004400377048479196390504470680976383]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 46471919477152967105148666724903612720368175109222411013413505555826113674390398323138621395849143958516733156402031982488613024281543010162441596123264282126080331573039244542755181487844768155164223116109610272984454320690748070455414973034702849391447411827988322568278269251261905248964940724015192182810427826480745299112844915210731258013009821171003234081642559366720662856091430029330742393680062409304890344434083414558808268395116952674341197028679830733069356291927176501894930536875889676262739517311019971632756442570942373503334284540361456172796183841409555405767711630631475397365329541859058776991185623022082581069495999257951184763986863871282216999472855445510729442991977464306293173138860840400545320372111321989887895107499166731974533803213628398324724162432633914338162472843666714784165299550348153202275645200652619617672590101475271548251611280485899805872088468553839777506701315136878457277959804774242111630109224810884211826818540392114931626021535632020540858652909039301084867095219823616877762226345300004090381012564646314857447029377387785164836588626981378182780474607269828305457296260720334053805615276010724366084414212490909029878425816084490460346079515095375189833148030116506077899960737551390389093882864042858968539779310734283817663302167251446549014229253003447599917250656322177966719462488762783520377781477514356484181268655826544248260044292428728494717209709822790905019028917688952820344807705602530392451116671037812217493872564794942742123011741808287898432249653120655515079424776131120034953577947065913707958356659722468061461189002960500460816440581236032455054414638194059620764146452645099446208134503654676829957321894067473310408108706378440229391477597020664807406884720888830771168521528587990235735042845316188231931859680686423639555274398740671779145603219317482427209157071641510706925585082586847316461901088090074210774443209693288430792461086734653575808352401678598692573077843600657518669752520854517900562155037768052790162276488104594865930748922685199226648313751993230742538508401617702887348912418997610569249793966562472644191279256387180395620348787352088469011972242804559988029651633018340975114933492443460469775854728961532469167522947154641914110787119736434361672397307701270828652791082698322331777789994063307502448496783367943529079278819195623407141398934208394663245350006770663558602008615092620741783609009020368467951886485701663027710678898952006459082234794625155550959582567978755883322530288332585098541390281915399679376609823219614077942108328386944475592038758362885685333783219576990863673429745340973900013783321835612845039243028062283193060020244974446880654915121804202939096250671230877910852475928901970724004002590994488375215608608108597061380190460494697667496312869139342455104052742769226725942435096261523302856261171086614573778653667706363062859903700253)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6302367041576151343663228964288209911321599288968400354407,696973397761173752458366480077894745865320,28383405301005964425528955250003622237189136180031198621851723410802228334,12750672006957186098636999660561919220831908616320331203177875598805887566378372654690143419776232,1238076657496366618994812566761,28383000821169001802235381374225344249074563752421003001027407163551923436,232516303870446957152066734207691315009036069964385147547753691290660372757832,3464721778320771480527107783076816053336397985962943900172799798689097,2287990063768978781201242537290,51628377710592321761291068606394327385164491226298802561301836,51628623005671524022231093806338502000345863198501659139652941,276871021986051799087103310,28383000808003759993003981923526022557230679644628769231155262323416120655,310731423892980938812472657,310731423965038532850400594,422945697375418604251552084332048147056584117391149349561880034643,310731423965091309408533844,232139881090439204602035541,310731128745075759459646806,422945697375427583717611845399577590496196326234022115611424079191,1263255766827695813455123735332400299162968,167502525418376822146111894344416279897,1399409924938080157815483147394946203958618,4129911850349087022102288153948,51628500406018754722854497004400377048479196390504470680976733,1328616569487384284585354351132468401585506,28336793219106019392868,422941478942358100741605788089908517851164128786520773434486832485,2003710194002016743724296324674700803751271,305894244352561382026788200,295012731618624760841420137,28383405301006165292721629168983400815625834553654897741566277682388548979,18700092864854218712243083070790975632470521985304698950697274040052751279126341762425,213351479175073726508293563716667063676,28383337892911974629516112290670870024192692335433735302369392077894335877,3464769505385954118247447871440678365099297039526236216491364066803081,51629088884306447224176106609658753244768431292657876520418698,28383378299914451188812752160888172916433501399933541100346043914490494420,28383378299914451188812752160888172916433501399933535787575657698012970491,76737397767104161091732624482895467461243816927264042773003775]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3559031984839056073906509186131194342837815231002053899490622592217151776916104326197984335368043139896177286108755343005920472800599716868957437460133248096110262265000970605894820443650256047295745233947318985210318191453982729565080285118207948895337964870063946843823852947519566424249930928149374876952895965606683427606125864070840313657006181275426726408156641217357093042718445817340412966900744977060583059743437620436624982829411931262187701301063178161163232028917477603595042917158886045552525007607176442513316858129600005582766514067730020779081910504889082115197875002003822491402988325524786946815320141844975359647262864581644870099409977014506583529440810225959871374973795031833657321957044536078186820509017212015743093624693008957069944556016149202530157424219075052841702233954225259726314490636956841263718819861193888818407609204230587384568125315234624600610600496819810400445968323768469595508758324079622250896798669444751914331319670446668363783947558145180897180096841847312265942673123246525972382376440146289093040079263874638221398284557277642582145401690812146987729747157431364459692498981457437822353799279121911350446412860870712352228950762101178885340786092067276414140156387685471810251893070749031672185608133755482182465806548534042190490051419760289268729029740800158057295583032301339502979660912882785768499506075131616069995164250308365064040307230008871010511113971241306786227278496808475012194618061822616694114778651776102962184045226854976593846097042452527911421114590655998294728530923098795180129011291648379271483860669380477879606895204707719175860093088748363255288698769865865340385233718083983814338458428575862364191467328832375180731928501280584022855018905432467588349545009384943727343545132605880095770251103665762638203123731934269845443039095029715739788938539565256489257874277683803229848970660918914661244845913580756594172453323322049113283276766640368779407031682978477854795871836994686084307554166213033402533898974546554227774177094540628921954980095310352103433739718788423540476684130457747954630804125302690507066923777317525972622806578348701520338073786618796190400706728095971824592792639781468842625922048597627584467943196709616763455724293845634418249679958771021856950529166021750823079960536233696480569637409576404041359606967487677051058735001286579189081885037628070256884971818976890630269093430443767913471158381451613535392141803349993417473575897983458867600692230856204672410362725840374982420601393927102197959134080365232935698076003305955637409913859464117622387929420979805166449792944004030411305790508663748590473748547530961521627653812303029688934598156346993707612682344081521443805825974073165833981749172634209662492626945205780989196517351055092522899291850617943139000390458887160880358681813363775850999367283117128088266442570039480847324806164011414729802273412163657340376845297064803165584548004798131126096947923093796633098270106182686396408)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [9367358125867207164518142637072200617679968248669205577216,3464757985848931864621834438856269757369413603701875058747036432350722,3119711665072991588454591217159,3109858921414632362676747091464,1921999889265803693847849063797046344039946,51629064364377793369954364899845918076331444153210959651880459,422939670205172299869031711801369147135790766966709755780063837708,422940474458850106315839531372593689476744172865155213439867829787,9991779316013724573493391797253677442946547230,127826522054452615546337617133060214550449395329202934264676821140991104635148854534880801,51629088884306447224176106609658753244768431292657876520418851,310730538016849450333945381,3464769505385954097287687247443581647617985269949295880862494484610609,28383000808003759968442144708660029092179006744673797225415955847559626291,232513542619166801862688646861039013265111370416016200849985694515917739015732,3464730012271457392145399596017048139449478073308389456107871359221303,653316937634229391057284056543207496779757324652108203081792568889,24989077542822864854470062235631162,3464772800412904281852706367683380086815072528628481969725773930839625,1047162329732790011093882827339453312017313313584018842531377921170900696446319622022757334623,422945496753398276280548892268646577511975596848774958522903281255,3464771154907979161709183248166919044470532503084748956359017912090223,422944692793911712598274392448163454958131889567821655864933367619,422945496140238415660450600004132255500917774388375533340734013353,422945496140238415660450600004134365010186390300995663339539677151,249128281806435488384025075617797892982609326754524538898031767218319899133913848514708203447969113321146307271118525106557173737,127825671862582220275835735734470482117763763511752685184427851181399698466735618102312959]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 30661975173098176724246311699169060556938545287410341115255988528985355597651818731222223083532194906218699705322045321619627688069564314561334098926732844572193467563117129513472109484731909768777107322127828725768319252651652619341095216176709201917976931364575571506781963549262808939477588079297631796520461427552314018898258084365312732605972194060866731417419268901739083745727856422502308592839259738672615067294564029322112706908495763499158692725267910881028717909728789629242748663854629559173616674060199533403113492878452516457405687201841767625312748893761374900451168836744667895558542206236862707168469122624587206944262512967872595521405165743945478740354189855427531844726685502023791763740246244543373434929833713669985584217003713167996092927733021939193747377330162297102756903467157574266030592935138530072985567102454310018375952352025756686051604205381601902228026036766872985417735664591026004783788011497694251719494354379847205960118333382425334510435942702002028467788529876227832533135885753717740951617077469067375528406928136202490227199949485897574466433079728249114397047032325999836747527687347173302372944761030804934126038857045925120951907742735360142341583714867328267697061293453447144268766806538529287321504700916715355145494247731439909758160448676980421494489285113158286949165424609327926933560009313848124865057502334118412437511796997240346639987153352315548656890172989185409634004495906155530038857354724851500651996747399102088313802263353319790773320996590759318113817318480245844614847451722758521718281451371664511786508525755783346800018376319463701531094896485988916013718101397197611013971222445849840612526057671449161968266963395351327255713617134689546466368162590211747971613951691242312802281373375315122236675521364705160803245399507334105479843030496270291093783726081937627169238218742861713377397279812003543083771975668620425684945554882054198815088031418935785352282791180476652091329843946440521198511621659915579846910677834310395877496284103273906387566461858231066905977075636349372682321480982459027727103804117273542565813270322280192106900084176051203094226035417162938567440094184724464981522347462846522066498160075625771513756735580171224407210412019352154235148904007105424328192379751866859070673002235312044185439110689747644034656740378821659281491255303533157874891863347100097546525872410372152372323930261932259468115813088701257908643936461976163870387440766016798958361285695152213152985916294678625610911746051613572967546047197305368333873570780180624882342668557391263051492995977642669141170981765168807455815350933000392995061529548113739689575084869405042211375076131448328290988387866332903987595324634996754224549743442578990138698665670474507062147548173108478008215508715918470577536826739527953448604408637020437708139344175912129326402102652574070227488)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6302292201000039277501351066814734084282279795230325882925,51629088884306447224181552457731158553154473045498220168626222,51628377710592321761291067939346410615193218089319340721848511,253900722135554465212455483508389822672,1682441102953463015569633340165081523175635,1904777181576404643257999255111422241337579270902378999514053094365433457649402166,422945295272982883286666157258870712964560203873335247888390046097,769322778442387607116864163741593439327289888220660200,295011698492808666714128873,10304662541234239306888192411353578,3464754694840503849056823513620285365314099080530647539546965782315503,51628377710592321761291067939346371001111813383189158180438513,422939670205172299868987110307646581614650595271157065723059159540,51628377710592321761318298506501979264764668852820702701830646,232516304045686608881460723055437296481114909535504638266152264178490783187447,6302292201000039277501351066814747389549845271659622449656,769322778442387607116864143898282969164622051943596542,6302292201000039277501351066814734084282279801827395650047]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 35089740031831071821875921391256837056339960856681309631421843167611613468965126867963402953715995970803410291594423498068197446339981663039143559368158240919303968432635992180692426925264349442151958377958640122827027319183071359397721864469925244599660673745903900868022947172845071994263281323302469242466172678620350988987766388352597524423061005293975477877075784568323055029067104209538880410495443924479085358477618993748070504491645246088065726364574683902250850473887122371820081458778218928574416915139917794747203103352357770713776397426564094398866789140534095261906547969813495075175137966188392586460829706107870293321816338019076938103944801888167185999785871867878936600086127405974615654817608326362237598155627922220774657185933769112907249077607796882357916630201709689060383123117051859383688614669027237367986358963501964751946346780863623995120853042083287400514036587109668660306524588216925750820419652346776315532392942648044976476299265579321229617924428099848110037939043351228036009186693645118254028949708721730638173563403993769943135607255138027608977591646290366625175105926571279229816056753047430897579763672952818323389075102789292256505647823676170039059286704211603285513642981998321774096807322731909196907568918002598703403049275752814837893400603874585965979996042477979609796726949868604381036691642836119041073292867658795922540415718296394333415280327269006341346753002582445473714542838560180209268413348170092628795426598858939612911593877931471923249075273400611175015586170066321339683367321267877712443047570860434565507469363679188595956883450168798465468136439240333982371560817560690855542409054563307056847686879502432678587918213023397264685856937027659124388538878627413462648326890829818459300127102215322656711711056855977575117225702934677269888323523364740876910105049607404070891792498045517942414871432889357411347502514226583123300867531923724637030424876948122664151738012428719990611394911860536506375447612575710191029971236226097812086445861581629111958928735339862780834641254852672320587103759243526778836386662559726941955450505680725188165824018776087964209681566701922034161008444052042020264223951119389168914884906047726853806941508187371581032621690190734003665065287369011265827046141095288983241592960274075084110819783465858983824059977191816625382003445861677528873262417563096615563321959230730611596353589188649333438064405384972881956500959711754865535003668344118339938169338122179969404215567627990087109743477907109104851420458279805101790628279596712354137072970276276475874521058904122346882749806875068370017898038456805593443157264394365670402766178497897767238141605826790996460538607251133632245471185853433567837078058259331332870494675087245885010131404672922088065546807626343399370367311353609725010843827040619987653988983082249058592448534029546425100)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422945496262933849766563384697703649189894086324164488556130353779,422944692769391791617571391982923114758956652743275848407708877431,10304662541236600490123030164849272,2786653348949396093474473661298519157896278434366225128926223051638985079019160186,310731128312659809039598203,310731128745005373267165820,33797732151842458157694,6302292201000039277501351066814734089005294809640451982134,628634369274411300424959518804847320473375321153214187897869321019,769322778442387607116864143898282969236710433649607484,76737593905567785696406191260357329014197966024125263576843071,63078620529366368354299513475457446883080011915989307200488257,47377051646148750608432686961412259062814047464154063539773651060968932163,4233134566412855620062589865090641140664147433547240027153292894421828,3464721778320771480522722742756351207541382659261938137868158672683845,3486193907448908450642180621168,2831117511216525512517124919541855680154985056011363067073438517313600904674689914,42297366334910895660880706646776373777651621180636897812599639488817054591,46493628113759558443641038211040805252741895435716492838138454216887026560,6302364048420798089974051509467133020514792070757198611330,769322778442387607116864143898282969831185584462513027,6302292201000039277508662794644334638336946676419609772932,6302376021042211104730757434053282632895584902515296322437,6302304185313733016190521886536384960529055108451880158087,6302292208307815089441107207339180850589420797708538758024,6302292201000039277501351067062339024184380161729535689609,6302292201000039277501351066814742553846566819739993392010,2282726176588596010991092734540709382874229629174342412524298778949378511240709012,3464721778320771480522722742761805030576302650748262733150773717517208,232513542619166801661478049453342958323144382499399935715466953614662386369461,51628377710592321761318298506501979264769391147232784169583543,173989685601549557485548783399512403502306542003065595743505767087776943876109294675369640573527002203323734494000630744189027324,1047162329732901207689327478261874459182594419948807271166435789182399031777771640858166445055]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2635321523721243485119093644517215460651461710113530073825214925604648421799658119785819249734835067443961381191529577897847249293357027992122011001735593617573938422469757155698219228558441691188978370918290656967780825499393465886290740525885292358542909605975943268987614390280872486383919616775440417161304063909564763829131354776627693926923952339979035464095660872052287119152006499318731967190893287994519732952024947252372437106419037723241478969307366363379263225055111994980814999808381425142803700086749388571210097422171745014399744164520476398180407699921748749250931811931232322974329418553417091981977005495700146473458296387946754079064421377197241189963684516446817787718800582440635712100262701275695555776172590379593799013943723954988176329042388784673365935203572740679708918993986197242401663163883316585304232308580608784570585548859657093215075483531264895885771807955654720626384640309560247255198816826226840418568538320859879543051528484163969263268361127689237457356674685006364851268977521610333482166155471797033701171902500535699860853453418070038157816147405300845776750027785239694954138994128389380398376322832691063832284056579781938493193056649036043884019657963325131634467495139878710989977701504669137830946056875991653945612245427348119438111131276652028683641480711359730135664179155842559326266989214096139643351163934832128403761251049061748611495098788990127706205200507815568403974871362113852111479010636528250354102853340480228168233293885943721503301356624223317395892954594200982324536372814064499438710662848562510748771805224834298718651296615251381769616428587069387983814738074635425409833416436922728889288665598974706307423918644509236962572607141410683644195739332841790515622849111480011383570241347745521105728324126748601367253167870275628037565992608492666521963221149030687358939010568395828441327393088944749737812040627665094993487874024940165785456221707192816580957027919656740404462368928734283459817089260238326387113370564219742466052942824248196432671795791626200221637212114840600163470123336161352282966123118010431305417647361927006466625543481051569476752410894660250451321565456232011028829063464002413169942076002662790818405716431740964738738624811350200029657281328560028420589961117862510701482737329017174245126957182007026627906718986808556347912947574845739209931708026623253693280701009659303949038888127096479165687145288313772819532721186129662037464126465027227230550547733922988997493152842166996606308048680824438325553908752231018077905122265092377624136221577846260346298220863056142068769631063842538982983183574927979458783460676562604440876466906045657967058931750124099195520478741060559153723672799747092994661706882652890252207698377029588910033491309283694251439865362798378372224050408038397225901437766512296285955969955979540765508546275302846676731106854558418510532071180560168968607260474578673801059576824454773865924220295028233882415691345720217632341333153930276106575381748689377272488917468950736809047861426971200601231362015496338256230523422)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93911471977830518446882830065708370259353277842631]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 200 s26 17408 (Replay.Compact.unpack 200 17408 79818647059203679751344298158612816607116477513842132566172152977139068504813438763262256024150915351687542513130140004819444537249301574994131417250305810835324564194075058348034872457373761765493139433261735695998481509979299800448412614409043648780064749268013345140748214161769930040990369014127510010390863829923812123610978560455294949450676471847253178721448796823615442427396304079668623129950546050202660644790057108885775741732699545864443580861370139006014016746735809352115977290359782381561238440889632869004179208825025430344211745499950669915592916108155763862016224189198626337815835700368541837233637236048105479353875783849138571077777804065053850126816627849530194132864415937595934623743903276989875688898955382663966187210922509850764095249411319141855659003616696611133297607552985770654447148914086195118144151376434248943618699147011174611640867026737447459821157505286798710456528645276329456227962784717731606785920974557216072796905834591106382638896576710646976634426703815701072097902055995221123213649528534826415874554564811732510311371145989)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520680051974843381573455998967197042434992607461230306656256 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17607
  rw [show get s27 17607 = 231584178501592337520680051974843381573455998967197042434992607461230306656256 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have bit10 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520680051974843381573455998967197042434992607461230306656256 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=113 ∨ i=127 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520680051974843381573455998967197042434992607461230306656256 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520680051974843381573455998967197042434992607461230306656256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520680051974843381573455998967197042434992607461230306656256 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=113 ∨ i.val=127 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
