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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 42334217707533) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (leaf 95118293082253))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 7527046280383705464964) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 26940249612301))) (.fork (.fork (leaf 44532435656717) (leaf 82209907429036952849072140)) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 14844816416771) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 99516339626131) (leaf 117108525670547)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 31338296188949)) (.fork (leaf 48930482233365) (leaf 48932092846101))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 6789122479188201341064)))) (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))))) (.fork (.fork (.fork (leaf 87421711769747) (.fork (leaf 120407194837147) (leaf 8043618172539877081226))) (.fork (.fork (leaf 15944730714125) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 34636831121435))) (.fork (.fork (leaf 52229017165851) (leaf 86441664369572614550765582)) (.fork (leaf 88521357582479) (leaf 122606218043535))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 87045020344130017658339344))))) (.fork (.fork (.fork (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304)) (.fork (leaf 87046201075363972785569808) (leaf 88521357631641))) (.fork (.fork (leaf 106113677910173) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417767637123) (leaf 8338730055520019054755))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528357404707))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (leaf 8412526040113556504708))) (.fork (.fork (leaf 1368103) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875364007))) (.fork (.fork (leaf 97318121824393) (leaf 128105521160359)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563)))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 129204361732267)) (.fork (leaf 8633913990596238000266) (leaf 1417261))) (.fork (.fork (leaf 26941055131661) (leaf 24741897609229)) (.fork (leaf 59926403964965) (leaf 59926403964941))))) (.fork (.fork (.fork (.fork (leaf 26941055082509) (leaf 59926672416805)) (.fork (leaf 59926403915789) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 62125695688749) (leaf 62125695688721))) (.fork (.fork (leaf 62125695672337) (leaf 106114751783085)) (.fork (leaf 106114751783081) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 1466419) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (.fork (leaf 33538930286613) (leaf 31339638464533)) (.fork (leaf 64325255864341) (leaf 33538661720085)))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 101717107957911) (leaf 100617327796375)) (.fork (leaf 105015642742935) (leaf 7010591510958326464662)))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524279119897) (leaf 94298575369917379513745432))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94300641436780481776877592) (.fork (leaf 94300641436780481776779288) (leaf 94300641436780481642561560))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 1548349))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860085) (leaf 68723570860077))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472861)) (.fork (leaf 139100905971869) (leaf 1564735))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 69823216705591) (leaf 34638576082975))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 1581121))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 141300197744829)) (.fork (leaf 141300197744817) (leaf 141300197728441))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197728433) (.fork (leaf 141300197728417) (leaf 141300197630113))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57729259987013))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 5302231115)) (.fork (leaf 6107537483) (leaf 6107553867))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921869) (leaf 42336231399437))) (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 121510062301387) (leaf 130306155323595))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 8855446076609906966728)) (.fork (leaf 8855446076609906966672) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 1744981) (leaf 51133264076821))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 119311307530437) (leaf 121510599237829)) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 118211661586583))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103972048106303450790821912) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053652125) (.fork (leaf 9298167940976811344076) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 9371954918371161129118))) (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 63228831621155) (leaf 106993846205060452603936802))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 134705812644005))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455)))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191))))) (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 68726792478765) (leaf 68727060930661))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 139104127639781)) (.fork (leaf 139104127590605) (leaf 9298240007368016167116)))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 1974385)))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419347177) (leaf 141303419314385))))) (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440164409) (leaf 66527500640313)))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956283609) (leaf 141303956185305))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 69827377979507) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358887647) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 9482770506747171700960) (leaf 3162371))))) (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3211535)) (.fork (leaf 3457297) (leaf 3178773)))) (.fork (.fork (.fork (leaf 3195157) (leaf 3227925)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3162395)) (.fork (leaf 3195163) (leaf 3244315))))) (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3408159)) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3178785) (leaf 3211553)) (.fork (leaf 3277089) (leaf 3178789)))) (.fork (.fork (.fork (leaf 3195173) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3522863))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3178809)))) (.fork (.fork (.fork (leaf 3211577) (leaf 3309881)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875))))) (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3162451))) (.fork (.fork (leaf 3227987) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424599) (.fork (leaf 3211609) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3162467)) (.fork (leaf 3228003) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3457387) (leaf 3285391))))) (.fork (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16643981319)))) (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))))) (.fork (.fork (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))))) (.fork (.fork (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (leaf 16644694136))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 123159530176596) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 15, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [9, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [23, 17, 5] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [27, 29, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [27, 9, 57] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 24, 10] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 38] (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [50, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 2 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 0 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 15 0 (by decide)),(m.bitC 15 1 (by decide))⟩,⟨(m.bitC 15 3 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 27 1 (by decide)),(m.bitC 27 4 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 40 0 (by decide))⟩⟩,⟨⟨(m.bitC 40 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 43 1 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 48 0 (by decide))⟩,⟨(m.bitC 48 2 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,39464374277,39464439814,43759407111,39464570888,43759800329,46182978195467,81367350284300,81369497767949,327691245096974,362875617185807,433244361363472,327692318838801,362876690927634,362878838411283,433247582588948,433251877556245,59379265671192,332092513292313,340888606314522,367281180872732,376077273894941,376077810765854,393671070552095,19596021792,23354118177,27649085474,55572729892,57720213541,53959954470,57720410151,62015377448,62015639593,57718050858,62013018155,230917039886381,230921334984750,442056560644144,477244156055601,512428528144434,459649820430387,512430675628084,477242006474805,512426378563638,21208928311,24430219321,398961164933269543421546555,58794086460,63089053757,55033827390,58794151999,63089119296,63086891073,34536232497912903700547,178141553659972,169343313154117,204529832726598,239714204815431,486040249208904,521224621297737,459650894303306,486039175204939,521223547293772,450852653797453,521227842523214,486039173369935,521223545458768,21745864786,25503961172,29798928470,21206896728,56109797466,64162861150,55570829408,408630210234900743977504865,208931102888034,477245766996067,490440443531364,477245765029989,472846644777062,490439904563303,543216462696552,208931637792874,200133397287019,490441517404268,486042931925101,427975384820241810414702702,244119770468463,230925091967088,525629111111793,543221297156210,512434432610419,525628574109812,543222907768949,525628572143734,525630184984695,521231601340536,552018464051321,552019000922234,525629646016635,31947657340,33021399165,31410196606,31408623743,33021464704,31947067521,31946543234,31945494659,33020809348,33020285061,33019236486,26577834119,26576785544,22281818249,3664450022650534889795930886282,66311590027,67385331852,65774129293,65773605006,65772556431,67385397392,66311000209,66310475922,66309427347,67384742036,67383169173,60941766806,60940718231,56645750936,302267762492004626020765849,274910391472282,266113224183963,266113223659676,266113222611101,274909317206174,274909316681887,274909315633312,257312835670177,257312834621602,257308539654307,547622564827300,547622564303013,547622563254438,556418657849511,556418657325224,556418656276649,538822176313514,538822175264939,538817880297644,279308438048941,266113761120430,266113760596143,279307900653744,279307900129457,279307899080882,547623101239476,547623100190901,560817239724216,543220758712505,543216463745210,279309511921851,274910926442684,279308972953789,270508584964286,270504289996991,556420268658880,556420268134593,560818315169986,560818314645699,218839483159155665702949062,4107749085576597704,379611858025047785011482826,3723878398533908715133967536332,275657520292919820109484237,33946116849130403926224,295012731564574974149791954,2505885644570463920013420826836,394127675786517427570020573,2047355393945470920762701143535250233823462,295005647204103767823323369,3367337155829698736959615799535,311907879299243541086212337,23909610725211147210994,2416152820,4026765558,6174249207,10469216504,36780085498,38390698236,40538181886,44833149184,3490025730,4026896644,7248122118,11543089416,37853958410,38390829324,41612054798,45907022096,129756600832273,116561923903762,116561923379475,129756063437076,129756062912789,402469848453398,398071264547095,398071264022808,402469311058201,402469310533914,391706724319651455163306267,31289353326164871090460,33650536567599693697309,394124871286943072905269534,33945864629959086248223,191337842970912,200133935993121,186939257491746,472847183614243,481643276636452,468448598135077,226525971583270,508035851194663,516831944216872,503637265715497,516832481087786,101210296620,110874169645,37635807919851809476913,379619974628471217820340531,257527913381994995692802357,276870726549865660946780471,111947714872,110337102138,111947911483,102821105980,110876397885,3060334074553449714211733901630,20203726429766389912307142815322436,114094936389,29856974723800339790458176694391110,461828554846805744978694472,473913975381508598435877193,494455678061052546466845003,2297839181240535331792960917836,22068380863841420033864592079065421,158197117715687752731464747466059223376,295012731600610359648588114,2139382855178826834701491671379,113021456724,82956423509,102822875478,1911609144309409902263651832152,301056917940763964056211805,3050464403865959057973161627998,24989077512599129068293972283920735,2416744296976998214624686018913,110339068258,2060165574030118826483497963876,251485055297462513474867557,5709682305685905030576451060872606052309700966,36750364204313750999400,461828554846805749273661802,278084965896596592349352300,19797493857452180284986300823703921,3268312835528038054057002471797,102823137655,85080896402689045516132031130746425724,110339461501,102286266750,113023684991,102284235136,2436495720376259463441191375233,297423793991242605182685570,696981374102803172644007211920283954680200,28042366043830084112778,229723062631056051436032395,229722914912994870753530253,301057360662582140735721871,30550979072081988686226,33057736388562963894675,3773395991840173693419877044629,30551231273664879989144,83086161844304760700203810415336296859,5493041759201970562852146082814963078116706475549038907857,175075265281858910523386454180783903663904088274178125061283454506124323526767923467260380,304682365342124629197099485,9991256565195364328563728368074853014678147554,7994239118959625117117335782944056857052617253825045271022,38875030319375692167724100704901160254061825338569940208960546264439788017,28558870808275177877519750536892915,1355837164756023428527701664661395724243448,1535532158532876009524369463934031325434362,2118109527595478400590332281831351447065087]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 20400806840714429412005269599362743690534867075463928753681028208789659812853901138616124873700412538239397799762760751946348461859084656487429557673361386756614300705717862652166765603796426239139551421264904358450330425819077596314887279904611377655405851460192652669471035536152715580775644215140381708620628787529143843797560143629799493525862559821135756417008895130372661712695051284435509345660327640418429962525510620407002795876820380668203560074448911613589181944309052377539752901092308927109226927121135067210749213500739248822328560547354244444242920956065761244345395868556356432055058366388349077787552818680556313710925767809746293777337552549517042291847038178728187321695337984801451630252034481483876696058411311663396701515043731402312223343902897356502647616659436247183348861062475004225258044684958118147364607038201578366185461361307165691546973347666380341185823378609656475440533319329932561470302723406725928739807155232427528896444196480364546682133028525403754163290833868067516307501591384725927443458390432031708087441154078228575288704096281834775311698602952060077141365891732128894152386279221466520157031773303083786347368381100798274751318782068234561355541134758115176592003475153780154296686122422357574896131067469457289633100753764028488946117235270859557173766772106993047209917927649777969856738471633420904028081221372273653112381398808413418395573227212286750316249669439335820027029343138240685034567962642526009657191944945588894022183266007677585713021921450371142230689149423047234894726896923064338324737637849647499706522267181344534651431753584913838663234051318296859808383412758943211105144841661208120804648484785742475918614481144957088148051928856974841034275516631266932019632283314613250511264588762716448284706337848586282116716521929978886117754465400170008430014139169533179403154820997859284629073266912179280277477999860054788758477177933906800983153748509430882302746067360823740647098737941454647207403298048159198213668124006448341404111312131896147488982902680687237020880082904617096547795722551877533673214358420274964437955207700835611344548860687099633978620027846857630827145426099273655667359389280852503464955080118447077061515708142508476800895434130662713103588665342270378452288217569855751501923799612636406743534279298446542725144757941491363879630535963176103567803480143774212219445531095511993427420023189029697843429958442451201944605854636549917295734924004016824362939452863885290467534544743940337447132132825688289079027272255550563730379314028727644325898388768426921719284875757116629139555831968236168724446045057277424927637910762841061663778839263902085308864171834474348628095230362958287987586982656410153389295919490425844540486220672006453567444890865329889664497170910725328061978919066019218074013610459524773958903806338834838914994681232043540061201706735742753675489637833691133609953963002392229789357234598185787855065916075955153715825809092441865153503580152963392647285238044548149951978223912148204207209959472030574607680605474844700970006868906605144955182753898721368365958165495772359148791601970782663833852800480941150281282559342620400100610023904630224936565867241027671530238323944451463493304206861442297340170743425749056446581191340018224217195141697665569038949431451220368502399014886643345412197519046145314333047638387494117730715881236789753314669636519924081700400243453368931079706363967481129955198775008905978008412699721718513908272583272719811713746241617991639964816231944873082266578469300984199341276839611134160845094497452064989825453061772311285572029516808865593227984733481253581647226484778135988768290355987978022894514715220066903125017266328518667735692795841399943100172726116130070621021328444693874668621754672470162106832299618979095642625450647502012779287147125475347986245985631550835861806566386536468701588287777060178753388453334776820366378595579270480905039532374619757464145923895961758219845261551386491360297738743944198450925043185094040133980851270787972145626975567874)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [23446762641284667271572897463931393,21012873488846466820699227309609480,102285480462,696981374102783342633197795423551758406160,3819501137640591890,249921312668153555985076168462700843815,422939670229683243940499777337558964044472585352332374409503740712,3773396000105323967912179667753,696981373615926277934134157719443315626794,28485177916386449789739,270827868771593333396607788,680625885226316389102213223646157565498157,304677791720802957804573486,466650384209916075448603439,422939670229683243940499777337558963965234750841179280626837525359,522716255105494647189502198917861308765043,3464721778521565134360574175949308289271017163095532073671535035323310,295004909280271238586569648,22473206980309387091223429402203063,75534425230103487293947617273258435862036447604095924597560260,301050571450086497807700933,3464721778521565134360574175949286357009136239257197536893014748075007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8580768868734434238697511396302568995048964820778208891265770809125708700779845059801285226721697766788013367991288497760633822334498135476973154574368458191410893295855779309977139315994045019466333849713091502257995582113309938122947846426383881774361470106346291085079054663403293268944472097599694283492963712452410151106101726338983865784249963764828025973692556752718565904411706005828546273174067248088372494544313662255471361847057412988355294729260081182194190251396170802410609094208514992851192933417822939330026291742841224102878631104557664400723579977050342638699254128123475333122566627381401564154244573877688789343688149861844714250339621691043574723455043931802736565512951490772125126749433752665439050211214861583064742981327336358156454187599844409991928755562148602164943394079882145073652104880345749723572597131670145296756723601967809186400937482983880841856482099476146996892843832783975808815964765043573407671194115421179368065765939951397519182818251416935749310193079705336673488846511476565445339793531105007096854680488866854189337581026777898687775559163873364398424190235590207767434945157357799895207238615675343695430285303232583410584681132799319931094933199850329350467396645568821585337032125770629349105927663146168291059062248285796478437202366341714894676136491948124014540140177900566502571116376660038507995685482727675729312982151069167416620897360528027129047908086584545116394903805522758239686498312936380383216922137465135375928832837674773328215855865583598733259342929467447130927622288183971280595688075203082421175238678494507693617557193004340129099273675247307088099526514062074790080514186250344915090820345108461478427032514851813023333310371113437562871433191041029195684819621225922417264394755004284211407297916056983477682771757733280567776547851537914546531244397949326895708869029511621694753858407997132945115829221090395837562961631608046223264654977405921205716212296274012936656221806390966551358224099130214333846535644099541079354702754323589940178137492068293110668201349651152198828771091754789445962063093763971804549831085917884113792877577111665727921480800351971257312292229319850183205321932374886035946547941496999919603430029218041182346768873159630156963003584343746167456973027471255766520767591535883783045904114603406196026370420333247851139913335232428139491135887348304484411043104185227658925525272942445876891908899300349550391510168490042396369781581415821434731290463035134937804124513772157969219914629531510226989926809725513173844883145498027947405888204067861065885060639485282293404041821911561715723119845655735003022744746155552147449210651807776473012759916729986850414911976827482065203896278550291973148158023614531186121768610992750004326246048744636414651819705295886648463672597094643794637)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [308304126367774272855938119,2525627403204806843238224008264,113022506057,51628377713584380363830539225776240718412445171033594950751363,27747218134252147840133,2991065041759606170366186558598,3783299521305122794240196154503,3783298312084155274431668622476,680645826567454980598539776853850388829326,2466236504464184582819367490704,105505985694,1938474340153056681989179226570437772317856,470277161668759962972722339,67797605706495997883648211980384343212,139589285895008091147724804392508112394175820993711,189999818905572652616558740197473172519451845062469320659409623025456695356461554054862008,680625883360314897316262491129409117263044,232513542632641835668945499340079419441832306273147475283059166650466713376228,301055294375075096216507880,84567037418,664302963572076130396118206641637491348972,299846663739403247293076973,3397321914465208097989865300757205907209196343950833979133957409347071]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22350205620575545816274112197129100328870786201809691822831775010232275923949455776385529698376959568846523606193995073013413917296533473866087756408679860928339688099922537532503899204326476313725346515033757171273842419212220035287748756868737709400518311120888028050273806489317673220797577011406785653086456845710272313197602068241482437510865058620362470785510206248168278048371095410363894192319610075040169547414852582603075554467721858010508557035339524774578208288433232276357078025898466925863401669050199489793225115359189134835925842062889682437242896828645667441151484581573833616767754843004110122920928631883753114924860340323744493139276414294610478799917340837012331266004277600357650362167380001232915132234837289215144364578514252425517103763778783660852104246591859133453407780726785858717222867442768722324130381575049235496725280321037150527915035797836503570413968638380056002137279327618822741295351639622753680447897052919607867155670174095918436576159187975593143259659191394538481647705122623418750321377613067699574167192876338075217537222691206018180844409190545030846789454826956752926785130750007293448392928016355550444732010160084109503721744662336807984551118536439289050536203325031161605630057382382722585615086127984460722426513940237220096329370150510458636141999223331161580073041060466457075725840863963898152306935539156986064568369355722959082899189357524487682232118680513057599367151262888385964143109987606631804635065538977511036767646051007208604610027506575549535824577858538794300615747350265703263959719266906703751531178206326547643494016923897699096026926699362938480144716367135384116503558113258918390974286484858475240671621690798329157087386832792572757445491903762774283294862275810014305555650493595702592649775540545840995429390382415047089392641757685728717555082666598259574834550773898612236585425213079232833581541038326651303302138335012869381694135939342910816509528624873436968569161638207648497332464271989726037910122645370897362543064502194759615269561287926132513838093504897504596668836646041009979117290194984941564218350216430073138640207960208100024404860817398878457573172074685405559815868619664422297918864547752350456358640038754809765986486089369089680494457920738171518150564247470006871541761092387397011459663725591538127016863471138999785339222595131813653723987708766901730986790758540797328568612930136107328425501451656257657689996128559463617584991690166363193790103469443052337569021553488155305375086997836625480850373955203234167060276167232468047956474729853184701649619159294032841629087029884858978174644639747712589727651682923675115681162778545257958832219915517252230299683325368772180286973791515061031581591954974981486763436645433442908637542794800459045675452348338976843494030652098963555277346692245828283419826)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1399325506383431405696096454531692566287893,102283777675,680645826161727554313344698854611398825613,28485214002356463539865,1881890119114936044387171767969,233350725533615477018629996,27009186215327559358326,3723877189608053071708579174264,3464721778521565134360574175949286357009086715610406619705526077265915,461828407236833154376341502,696982703574227492932242776316835566327807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9864416279623434893465490091776350941459599699563626989654778668269027976903467061792858030789387990508380534363473006611562928969790856896649222557729519338323661507514145217664317871873627982034953296915798676363597908717172103948531243294537003833560078288259341641408134344625884866444239540199739647759896492968153620478353970934879681799300601786372717833599611703287987503858221511521305560983798255483510314044205266037230686760122509152655318619457234750244734636350136805808276430752989303801604665167414585040938190884105025712818449957217654415944032076899518509337267468026364404840928755209086588742297400600972895914379969779304441658689888983095544520388044624938191407106335704354050004244540513029455021138504966520763524316620961687580266127267988301722931146082577808934171983369151234061051219391950020230578137327165369910755718821266319584750690362249534970507565102547487656497447290176022422794411966719246430948112543357771922707695925038887244939164831167774347359449509836948683175574390777403265637371212528005718532512642790389791188822202307588209363014807141775744067580563501556924905122374317191553417810827665987445532498355259593318461265387098731798026740632506550462961756683092027632661646706144698166598996397704714686551918973604285750318247352248392925773778203845833201868840791022078464873207069866584068991828561302732912687122665741736534404410391394708082239130369799690961575402725147213161353772551511787269009498389825041879656843057876745636312732933141523282308702207358477299515328162829157677243049756937089191331612660508199138161741801948570311741509732143795300012070012792029721135612923748492615315118098912218520973356989223057714126557512593101978740972745512323720051699561260323368518107561952381415081469915613599358895372589594409696107376870296916347098947459863742678739295995024756463311540293076376867490920861555572178598410910388275332596374188052756994729465665600358636822048939874636457353107846663155380537020902678626756986175267822164327721900003971697590421588913517058149968050280568916468708492710936435994444015450303466252394373056280281992424238023696360512460867315141727237812671961657162710267507228749345778385960301836817753389357377709756550004033550236810903346160414002110707603822122137310580476440169022286132867715639583786731585640421342244530994747972827381906077018865646362830868380196653030252648158082428468185856926772063322305596662719885644295033477045617374498505686983951359631333273297374509539396503157047164322682736167880410876713826930281521303280615550763384209306004564435863793731066285094871994959598084786435835308268364479213131675523633113426112043115951220676776015204592759375388656874183658685575449902964630111593708602011744615933121660098984162403895280668636)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3763492480381354750471275681793,10304702164991478401066422056654850,111948765187,94768896004,301056475002715806500067334,3050424501049752422387882793166,102286006480,111950076113,3793203041324257920268678076627,102284040404,3773381483992414502928971339989,3525797111177821447951515523290,114095003867,102820714717,295012731672674566863460574,3723878399419406515654096591071,51628377713584380363830539225776240718412887892891363979991264,10385831768338971542009828030421218,2357267556681259363553881135331,2079960525695456527984223688932,297430878405763610013014247,3050428136091370625695795517672,3773381483992360453135567821033,2357267557714277038278685792492,2436495720376259463441191573741,308303240906033336071002350,37634654943360616012016,1822452069906183584195434551537,3367343204000643734258936060146,2495908377567178661045159598324,3763492480381408740881655830773,3050406367162458202950262495479,101212264697,3654553756333927461526159759610,29856974740725743986936139547646203,696982703330798953933988280747377106000128,2060145021258005580073207798017,85142462235517521945757838936285958658383320815894,28558900509164714133691707377096988,301058836456188620449814814,24989077542822864908519858592586015,70456386216624323759461067773664434467,250276129730064859008014653,372358007887384040822151492,115170384197,2436495720376259463445487065414,461828554846790351815907656,3367340786149004507199608330569,30992789678531565930422283925428554,3783298311641415349487571769675,30506011840789780536677421177149773,93910713757940280361952302980223207220239362595171,301058541254246842370398566,250273620792726850219022696,297423793991242607867566442,400169500385016218778802541,70457359891139638563532955323616926064,115168024945,696982703006230821012279327862065770961266,30830520495764186410572067213318516,116242684277,3773381483992360453135567296886,2179031998088632935745348999543,25475914766627096899847914417199481,25475964356764217491943257934305658,1938453072505124126963317885607733932202363,30830530399284500837764636974946685,308312981777792938081491331,1127136838208771322268872063905304700950925,461828407164757958756637075,93910713757940944489033698739091555985227569863092,30506962682709048025230721529190839,1257893376615039338133994248636,3783299521304960605267365435842,295005647204108173386586563,114097166788,3733780710070000138491606800837,2047375332365407694500056957029573159164358,253899342941681107804233134087864162759,1911609144309409902262846527944,1257898213499594034883698891211,195868859424670205243169228,227305210955793596409878989,3723877189608053071699988224462,276871759909884336914340304,10304672454430092956116870290119123,1233261858865769887744533054342697667136314349687642591,1911609144309427916661356009952,1125508266148637091352974057797963615000727388782500322,276870283918123871910336995,30551285367443585014244,3723878398533908688737902828006,116242880999,30551285367441970371048,1911606725867618993227567110637,2050253591235152467878991469040,1127143484105361283242365986559695101794802,30830530399284500837764638585559539,187011872361933845936744202625996024094638899075696699455064520216628842083692055534836223]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1144677672365648647465061478702028783090438654133489215591791806288624113539902983322651731011891861078810749846470255025149380846726835245824579489890887772250347551445725905666064226802907195749359168355407862006522054528527936424814350625030639074197544144284773911826868638753071114553545370950090938103364518864861401639989603935364687795165298451531252808615759382828341104946465504452298071537021962377673252175809388311830780974182933026042654739992184831528030505458376410755921522946608080726509905154569984407060567210421939929551455385057958938079464128782785539891127980110288358710254781429057376525224308831077366038696449622557909116746622504148358798794124248698949806531346252614857338065892880588220666728822887288554337616282207506473168611477075983672773413724153338351393394424827405499779449092071714040032405470812097380589038162657494168946308568579496434779531032900966264824476025114749887388259398667622070597795868803233012546068370174464348925733075638953915959423158248722742906216021780969553799601184336340726477666597097148894965610226032634556862532778367161926552819060444206998350737993437331799096632251012564790820952471928762074903911855499080992673425138575789942914005040695067055946592594432902657278897832496836268655935853509329048761030803679025412755770085477029346561064344956413393560278617412341867605123527164836823118817657262174431851924261357914259516454631399706300289427407379937000252834717651068648631617503248983464557688675043558237195621581475134437869379207174987830720833919986059993063287373694493440527413838882896622946487923500386846505731900588302308645038140605628970069516991393042994615991720584182222985238226910050962968854472970641816794850250578986603430534579760936640534387173297564124934324622254908427824268846618254531464889344846083053398781769311079288754526495623582319138763414519564945307934807738866724906092767606978619965675505688819914830948843802266318873252776093194510223357222836073274524107867432268253139789390843491211597294046408490521858528060989314518538241829768653924131007491402815272008968086642236174959821214725814745804345377282359995180555201909172389770141344489582398364163656540537368023843983876121084671351617063418051191573085474642004978906974885112743015592978090087169152073870115352117787836421249155159670629968842458584491920199576550030577040137530548043440609383709604689940651162721600296494142193324819619366585844728339327676595659039733951496006592068163124436517281850160660603499184859778512927035245337681739462543453699564143709758884826975907428765309877588138924774282494320057725048094565198436177446971654299436171988039384745516041540210793690895707172597845771142377469985209359822027120189787128443727351406751453306504897861161058224695081952752283224756230996545896218599379072791977151225263893004300746296503099120337446082242022791166039495970542827029383298249343987254721845027542252556542799162303132947735767412363187847993448206310069921695759093954381384842356769429307378773892583646466702522394321322074016512234918570050154308421873510207418053165539066570099857715367291169691541388312866083311818788135627481281124696343276)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [276871759909884334497733145,3733780710070000138483015850587,3763492480676610742045980367535,99063012016,28558900509164714133691705498049202,2436495720376259463445486869194,115169991376,3773381488715303467134850046674,3119749143249625618192473397972,28558900509164714133691707108661977,77103986340849304360926141043612719837,301050571432061101766023903,3783299521305122734857977961184,111947455204,162184964378319173067663356096038968037,3763492480381408776077034003174,36749337333016075901673,27747218134218052377323,305885979580639835958942444,114094021357,113020541678,241814238730091270764698351,2268127411667032521142139198192,461828554846790343225613041,1822468994867658184605565197042,2971186667128732985185127275259,372366714822651027402136317,2466199027616526871086307973887,29856974740725743914863152077511424,295005647150034184015813377,5397335743342004957008384139956039195459459842,105504742147,34831632655246777522949,3050424501049698372594478258952,111949290249,2466271563903663596975080741642,285340734711801393967176460,252695751842387430690396942,680645824944624516937202231289189549873946,301057360662648111433390875,3723878399124258614864468777760,454574999821002989960436515,37192743583977506773798,3783299521304906568672933288743,696981374102783361978372380764608531012393,116241963818,29938104371886057809117016161917745,114096773938,2436495720376259463439580764979,23909826915584906828597,297423793991242611088890678,302267467254038449236810552,29856974733472189105270564448541497,33649779844097590303547,36601258895891119217469,23909718829193849740095,696982702356688631741398027796764844825408,83086161844304760257265753474571836227,34684040540910610684741,33059484033738884520775,288967363785980987213880137,16772098722737419833344466591986353492928371535,696982703574187872805471228387572096932691,23909772878986988362580,32321614270791040506710,3783299521305050712447506160476,3763492480381300700669818608477,256314707179050564649098078,37191554706249825000288,34240472037204135484258,3793203037191682791817545259877,3773395996563116707419159272294,3763492480676610709047746141031,32026394321216353147753,3763492480381246595901639007082,459410703171527897864084332,680637185043761743939122031412482794527597,304684728561435151883967342,276872497779647279658539889,422944692818431650386826074271690199077734451805173805154410339186,51629113404246429143389296049700420667996033541306637633362804,422945697399953502337621731372335929695480011760328844524117203829,422945697399953502337353953645247027969009573103495986158278974326,422942885233841153212249627701066554563678364855952743910706944887,51628990873446097569697984019631736828239140634939617485167480,51629137993018020695028386420946343257920768033895347110976377,51628524925955447460556864765773603561897734472824287334407034,51628770125240159304171616338531836071764141461816496235125627,422944692892006404683719542659811728214599430453471524251143412604,51629113404246429143503635577527368816751686596167499372731261,51628770125240159304133500060895178137613440038022055607049086,51628794672112692414793331239333658028022482330911202279332737,422944692818431650387718142193251497075966046211610188516196522883,3763492480381408751883483224965,32174472690159508331398,34535655962384952007559,31583672463447323909000,29517529023204852636553,30108185121534821669770,36750039967126250625931,31436639013189729229708,340930363327552033328274317,3464762926983458044621898100258278613401551519929041997450663509269391,285340291935918021595536272,305885389230775280165755793,411052636774753270960888722,372364058473490014717516691,379621450313938522672110484,257528946796054668970466197,297422908529495076428684182,308303240906033340366494615,279289906697023172663090072,1257898213499540007081870236569,1267801729533547841065361480602,3763491271455336935668464655259,3723878398533908715125376588700,3763492480381408787059264887709,3723878398533908730530352503710,3109856503562975099229216086943,35049271596843900279592537636477856,236630168396478300677392952305434893217,696981374102595161235098419262847787506594,454574852247050402700893092,493256788495342665231178661,4090301396164705704361229622183,4209143638755366494641562393513,115168222122,113023032235,4169524719433412293938318613421,105504414638,475112864947218479671548848,489619974782594029768022962,51628623005671524557487092191146529998807047589339038270004147,51628623005671524557487092191146529998802915266346197182684084,51628623005671524557487092191146529998804981554002782800223157,51628623005671524557487092191146529998805276701907962153049014,51628623005671524557487092191146549820355081138704166105291703,51628623005671524557487092191146529998802915266346197182553016,422941679662461129174934259229873266295094556148399790837418335164,51628623005671524557487092191146529998802915266427564802350013,422944492049255832994324582302076342502634082904854584976416873406,422945295518277962489462353283122513083935344006423533966872452031,422941679662461129174934259229872373750223707074406557620292557760,30255578934535570725825,34682797512225863113666,4863988760683453381,6302292201365414686837400840217840891414621182160300055496,6302292201365414686834076877792436804708924978452078435275,6302292201365414686837400840207921655064683149781835881422,295011403236843491831716815,422940876193385118863996192408028069275208391578403298603531934672,897986070980790432665326748704344868022670013302512597,422939670229692228522573723102323270776869019909877760583865375705,51628524925955447460556864765773603573990386869880141638966238,285340734711818994744171487,422939670695591826129804353279246874925636099829464231404744645601,308303093296032159240264677,2060145022143449308805405613030,30506962616218127946426125511302120,1904774467147267803964112144543203138102207521631108053455405771454982769916419052,127827554238124694510099167166950095104674015421504447347397925362031810941224571905678319,3733781919733761615448401386480,34240472021809630518258,20447046011897116604632826269277172,308312981777792936201657333,3763492480381300689674971225078,232514647329971055917215529385952457220368490771101778928011654572455078927351,167502525477800362327216208234809531386,28383135660400473635421153327521084037562811554134907643320938843090623484,460619628919076135833967613,20852614922617408839291871359671294,2476175089826333362105954835455]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 107852769306272247824279895159079181615868079751681205131668028994125702373439029649805299323654036233842779377440287293110663288314703981480594635120598926941120529796239597666593917460150816894755909941749853148717270860013841228636460850821621558918661897479694965424403746229190740515671635532539940652188234285615718425935381323724670640819814610631166109127799116155074085347959179734116239905956364151494265168841713703683996736331327076516781700978523658457559687981510895253831120348883753776705872851590413759330245604195980027808189245997981153753003681569068230174600381124664204616892412984888460827345666619395727455386566763801175298128568722531012431007180652415569173733874365190712015702979105305514109935187465497608997215685921931300905298052148032745380750693673228914268128687756085239308161109238073070898998882853490611222727479878466229527558132686407384298389871682881964450289537600084950529613872437024438996968078802249460456422015151453720598166699977690041760860917659018510845812340643181547513055985420708559691846071105679259800903504325725940128691327909454214538075081418630180873139225004281575048070869269180833672906303518786364935337682872458898028940177390064085745311624552848244699621223422213703814868720233977650986751589516936183212762576440759140120022321231769190018047252876951959867770642972419009328676284712280125725405158666678331973697046740066999153769569288851732317536950234398841852833069850844382063242172097193329148804706800777954313922086329233566045610876934235236557798081404515523990025731560916829069374404356274490523241831909420997140340113795534209646937956686985401126960263560466155959525321583113486542469214522375287090070650079384474185344594877407363316378432659440227278979505429286822969520314631455145485810901107171269649049228224546420861194958464804435953165051401010881912449565956884440446765544362082836601939316668828605739435165036173485566505637027649290543031371257502211779527742662478830322434563023474693597470489230638416543754676437470132314943716506916227023871630560739714786569619308762900861525391329929048443491057486917137925213179748293851656853910618534893941076672811199960127029209802051405588412238192143263120696024989464559698172181819880451638882501793251645891107356487767686178271254495400556796868188352813431203306545599332994251412814413056920679121059872814408186181044022662924877691591467076687953010010699257026012767649626137733499885104488872598786428570099426298263872114295194230547698098070554445499803517178342740882955214276341506170521408735102461557638219324507534685246913086789515593348028696450961732326510690434168861566822328774169405762368278416118903671847903433392697571060727421274162109838803720853172632019467958382946276695969468009744330865244206327747269937612638803930379760308260506854414553659515874606689925656236859038438633319786337191657070434563674532642869897774620060328365961384608213354902377782988536247593221786928503756418903372058245168245740016902030163319405914931387639032822238567788779776261103804847505315628738591279892439018570502215121935146074750644696139765190118265844476601593060201098790778052344972947693745359693509928108410718692640541415214598450629632346213659787449455378380079647032481192467733721464769095575032214834610146459415416591757506724428251343695610520830379648514506944708857004578043566903958842543760954512374969852302211201893921489217262375594223513316827777358030728988271986089483074924272683890831340312468107068572065376758527244923178665966819447651161612586205091022205642700)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2357271183311054189456251100162,85080896313483610685307660605618068484,2416739461273719753907621895175,27156778182317086841865,20852813059522141571217234651487242,2436525944407211570107343936526,2416739461273719729718365953039,2436488466673677744489534299154,299840317374780377159965715,2268139501663296588765872430105,85080896313483610685307660606423374874,77103986340849304360926145442464537627,10304702164988674459872449950358561,10385851615280202687426567234559014,299846662153940440689712173,36601637270827585772597,10304672454428764718536550725426235,10304672454427731070294098092792892,3783298311641415349478980820029,3060328028448395935792596393024,3793181271361012626553894804545,3109858921414632362678089489476,19148892559436573398894741836930123,1125473186273193690495435806302118689965776031868656719,295010370147122172668812368,51628598500710840168004704664989596638835188635282163386195026,3464744821812497814902151008679497156948157711188223220135164112182360,37045314008291889781850,29856974723800044570495395249560667,295010370201160965587344476,36455018197933184130145,232514868293736730234502687084792871262411443820564157750156694962377202244707,6302361055265801686321671591363461788872658275037152189541,34831632655242214120551,2436495720228595419067758451816,28383270479881270343482625795863496655064731070720938198503350640064240745,27009258248725089688686,3464757987657644503543231011161171574708461009683976197214655221242994,422940876193427023038941744056498642869364245459611236653887560819,252563705030938630862013134181615443065,232514868293736730234502687092100691675841596454199648591821049807264856579194,4130035162553881429700299627644,2268172147088005049414071229573,259947093583189105867267207,29856974740725743986936139279146120,3050424501049752422387882269834,3109856503120091105275994414219,6302292201365414686834077121191271284878908098197558041740,2693894148418124077380078541967,2297896001934774965064701189273,2287990063768852693607158783130,29856964820279730287453196325002396,301058541308287839143500958,229723062631075845329591455,301050571432054504695733408,51629113404246429277308106768711107665965996232057668408614049,28383405259865537590734717928155148946017388498005154690565474226552609956,36602375944750834130086,422939670229692228522841332044705638254567448529149540923547753641,102820191403,461828407020607583086943404,3050424501049698372593137065135,3050424501049698372587767831728,85080734083981415483268999769270230198,3423140386208718008,10304672454430092956116870290119865,261155133526676654541413563,222466703393909317098970301,422944692891991436348388739472890856380949292618873283019223243966,298631686324746573507534015,23204334450932379557535878146890946,276872497761632884370611395,2416716488878863553430177356997,34241282748907394604231,2227012519653604516969650643044061765901513,28484673513235432611018,10170119939399917940213189264935330838627130576,295009779797257610433043666,301058836456188616423283924,85080896432393560500852723380489985238,276872497851704879334333655,36749337333015270104280,28558900518836120726619945607929049,422939670229692228522350677535389637151609054523333647918664424667,28383337896205996949264693000716493073355556818825785537475977826637618399,3050387024349290319090063023328,262368634679266714182950113,229721881895320141384096994,29856974740725743968868964479966439,51628990831541923248567201107753133267597985529518841780411625,422944692671279151562562497291993214553866088679483511092557552877,3464762924773918233758478650974650583798817473589086672784979702226162,301057360662648111432375539,296215310875440560202358010,295005647204103770776640763,30993304718408160040302345121832188,3723878398533872664338930375937,67797524626382444011397843746247810307,459410703171492704633396485,2416692306525116194132773707014,24989127097901136785827550743796999,274495480114227357747361977199469600009,27585225986602111447124855753579787,28383337896205996753063355941183074228424855714527828881500855632659913996,28383270468362135791397790941427035793083601349100170737629829189258878222,33832128924828120125821589575048463,2297850062753611581562071129362,422945496802372276863022180335707379164433531389550857852806405395,7552880395151945573555582557327187674296180458838144195864,1990830052235756898354532097306,243021246520722781740604700,2297839182273679124903813586209,2297850062753755709945628728610,253908023169185270478725872963636600100,1911609144309572031850236910885,3723878398533818590357076352299,33797822254624552361278,20284826335851861729320266833141055,37634654943364911504704,85080734083975374691255843334925360449,422945697399953500875852316314344109735614179444363839904767450436,299840317068524611945897295,227305210955804592599899473,35273525725333334072658,15416473566350498960768513977294164,15659862480384950356288294833659223,1911606725867474862646596967769,247857539806734889492553051,5709682301696517132684382637595283649372757345,37192960029470452227427,3060255481682175350000681491818,304671740107816898998836588,6302292201365414686840723910197369435275671730119350066541,51628598503703995655062865032654482025454954652621706769112431,29518339688731844582768,33649113238778796219761,37340443892473248226674,6302319151091257607981123526126481604367964566616945368436,459410703171512495842434421,422944291231055125896776652958530941051978452776700630243999128950,297430878387744801109089655,459410555597586292834475384,459410703171527889005485435,259946208121428378947198334,513811036672437910421020031,279289021235282238562311552,233347625940143951204359553,251485055405562098671164802,1267801730861713414372449492355,28383337879747938220082112463401214204141415163581994549934553399089864069,3723878398533908750318340185478,422942884865919487956606163351089590940924410799982756992906599815,10304672454429650288379272804375944,10304702164991478743359784409111945,10385831800987052239343518724267402,10142205168611741242949953351458187,85080896363065285472934564519535353228,85080896432395979681468187071650700685,83086648750910034172654521025814076814,277154422972770233947747054236986678671,1904773562742426525465749712831989659198794531264851955262018945107219229152026000,2047375332365407684828060050250197219024273,1023691663359497750948041213714282748485010,15603949491956813944850474899610249321393283838685197636134862255543050816525440556435,109617440305272269612466644128948348147298585484692,128617809089700860333219428829049656055407378111897,696981374102595161235098419262841076456863,9317956058758073430759218042018397655946250032988809207206,232516856104530973598608845008893244386630310235450223559105785771134887042472,3783299521305122785448399150505,1881890118967272017599482240426,281713808976379604833344940,461828554846755163417288109,24340129601038615233457584094715311,28383337859998869714123257908453636092390509750744075621224549366648708528,51629088965133334578005637248011045729925461930119856410500530,422945697399953503433747959370513118348243636297541109266066611635,430393531643407235837730229,297424236695074984881855928,1350389322679107626046644106750268573064640,296213834703536110908841410,2505856635073736145526967803336,308304569071606643158719945,1238086333625308026694462643668,1911606725719918924455430036950,2505823989943959364494886542808,1862070986866666277898229292505,173989850895804957830616393489873739868522206104215593582635080738006132815167846891405730749612365005870078744724825707753414138,15603793845676867990494430865659796142888313551194087402282680022873409500129097326079]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 66788531703238249849188001113415788789032620464816258864331096384662482779992637530143868600545777650282814831542253237317615694928338888413661006249597653912586258199590142567215095399402639916751666757586734297540692046430508021554234945423810763093409042511960399437558949097396966984273569628785816489863472960386449977249309577506909248830152299948794449310300174995817360716054298648534508048933791423497136203733649714230413746525292374495765974384176168590399729940587370784292635519415184678265846757257631652208646611543480230228255270816156919235872890266678601064550014831496909735359031440790940581341805827229209417650688566976211997649122526034714054365658017766999180284641535693597970081771709270493821178798277478008698383766054842245169008182979637934294463880741596225224592677468757180103236654565336321442215743328605850594867119632560149204203855652380293827906777177844150995921055607906056089848275025073201007231829310350819277792439798574689760211592393247869663258164885471907981875040704527643727776564352970152531055121638753260241645606161367379185027436279522020384944162861904317812884855141336180716306264759887976158493640619983112296536431601138364587549715390481811259110794096382611610986712146591608487899298342465051948152046803971339752560549243418659836655559262106915823002559259739909950593004656727605994304823767739312962767825376888998309796284121485994531815291558670456099723011300269125162284684671687074055511199782261008248734971970370638595402307972427684927350048783174436776473246207876476165959699253046106135799416470953128621180754745530925447800653814433836320006342261082107006717469790120909896053560886410781104267343861759947930658615599784426556736556497518564738938627241645286158660667397343929491937476691887104792463343331741853738117700634691741713257252897941335249373463129642901410378611714318400498354433252418553468097334269595352826115137119807740976553278482427953841700877057515554358722094759031902269530962852935109044966451254346654423259335570932391717451159959015715290889070003428859040462040424333083150469242790586354963916214689967225941066403204684317613377589580778987114177766765917968753599704721768145457940638511904532801576000543524112547597808201920584272807896181140371399029827643777206073522464471117685302142576672782809031273780234022499211367883739777970366711075160171759204880717856199314371785342508265239298928498228825248968344071961044835745890897036284816406133450015325377782292069623162980508101600966524637947248994603312995799845661289473552107111620381171314550396529438276976766606073002364091411765392134552638909505051362010437328316248250349631640341164526521518232936046342176730788528784879151851500262555641892184913145710553970644862001962318155096381534438748172188350387113153913565487372058943556008563304701594538427037944483412013708052006438550896836497256719722834228995802270277295106626732768992084892741713896023986179597788038633710393964918930079165551021306823157387304411256749104124166342456410984822730714941902639011425319802363913287114711987185024332473534718994130691355101644876161970166544802306310246867918447417183167794806783053704694619835086896482878572650281256037408056605095509721477111034825077145443487945103317982049791686538845858499561065322887659899627537990522277010038766573831433034066576531878459064544258826588951700835961749897166408937425989647489452904725599587484057374211799301685571005444423551879324956385093091799473122200776386482668330150282943859498293037682327822818285209334442280478051709354138129752731354014188329276847799316410565213061084858454860750180081775457538838110470716666985488840722032663434641772879383874553519099365957928455728212174173496559950643608)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [24421288964529243791253746905587249,28383216540236858863688857803353659168324542243717563082824794626734857781,229721881895328943919570486,16958124875201041625426362242768445,422945898463323551629586671193395936634689309812803743524540816985,2060175245436675758910058405466,10304702164988674333771660383985245,2436525943521749829174854393438,24502408684908899866776931010027104,28383337879748340028152963172532764895865157757447465914382476962111594081,631635859755516942799583328910709858901602,32322569069099636366947,3819448340680711781,5709682301696517132684382194459074923416297063,232516303830007035745122860230474469562308099288336866759369312915474034892392,275666374730075200696229481,24502408684908899884795727566806634,2003702221067931203592958769146750083538539,308312981777786339131891308,2139381647728746745968543932014,3773394791769709966293831425652,31073909377149227682027411645865589,84416120086088964778120943507185507967,422944692891991427579066688711834898962931574994594094727306845824,1822452069906255648387078725250,28383337896203586493140484256345711868373778198431742606332425057833754244,2297839181240535336186712071825,10385851605610567035968202602880659,6302367043039080266800456941771015140928007028450897862402,305885241656822690489343747,301050276284162521898819336,51628377713585477114544760441331653667749703781417024508763913,85080734143383198392956350007671037706,2525699947904541684425098731275,51629113404246429277193767240884159516000531913866639436062476,232516855888783927744944257486132664041237490482288418015407983239124124868367,151133585647605209121988368,380830377106427428381630245,1023691663359497749737934586297354733592358,2079960525695456534581293457228,305895130102515090966093646,2337496788550188698825826803535,10324027474848199497684398499397345489719334343210611547993,20040902579736923990031048924274522,1267801732632600838849348083595,6302292201365414686834076796365655291575852791410721136535,422939670229692228522885933537096541494527893775050548235100069785,5709671410667825758239147532401347876587184027,459410260377623521054334915,6302292201365414686834076796365655292018628698972348587999,51628377713585477159222478740880987223977188597968400369950693,1904772657453999885778161713903207738532198619708759409854055008665440935215472639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 239023960371645272904386756449203552276663752021250504325305366930754956910210994371533296524544085023199451402139998937199392597758954244587529998447738304455534627552247227392604911286867120860445965034568310075281676731474202365512314340957908437501483978822496504735765333179175446192646800877712655692171009353756246666870054496774689926849626630451249986071717120627373838018853887903037445557736639475509048378396473298149059996811937608290179578766595642559670630364361352410556412452556379016582290867215585118017651435122711065990401685926113819144773901014879908833503347074307166609976003666559600703818403382095600202264343637082441672145125515807566191586897554208727072562443235106358178892853745447837192413727547265024180669381632533011779643330081576805586950134611625044188806727821317548151471712677383620032732087461962893766200413550472926311895743896459229848097775859630859639745298552688517561288980769033710174694134501492340402583043699238815914753239716131300899893418736911950487713790045877723499818163117622080575610705463818016592310409845221833620452136957915334565452829054352343164670739119913340131263007427081869149497111771976242630853793997411148328597055301007158495563360134183028786671804419439624986635617677101616928133580329626366718005949132951014843319515877820281462811766959932440552842710960719277181128032897748054339806517026294461918283576682596103145526316366634644884956070244486446869780541826236314625024298350872225511265015249426944647862078520082610034549566530276000072372368854884987302944903454376741714549534741208303049647595117573297572185368129367685073327241116310869158974485776714402606325915706675521573031288694314977890482359049854632853048593719746186397919445301505998290599151310910279704044658829842586048905911799410397064290282300280324129665663104082149836608929145905434182070730978080228642054195174277273025992643737111610156579160807650686143910699277161773854045639184889214956945654347264133158397914268723832870123683593856262504934908243231747870034690990977069651203982551443234248505133801606972143918305321577199633178995975627594463905013418034226406131838752113840521947761343359513399728107404596275294794862181178123139223055529510603791291233415176254502128358386265185594872294135825848848356575980797651874519509321527499330103907444229110890128170319627670266959988679667095329412110934508306007934784531055069201565211266427240627399319932089041237008766521166330186380647980151565744642488514664101916556493070876357361669153726858865836499565433217693809548400750147965712718304903715334900412624517891797804205308383941002675983049831846427287134784132647916960217614987540433107599601644189287735477176474204917209294890002806851275547882901384464287366132870115628315354295328789874775566687133600504192055104647617205554660727678802378675548147803718444250023489829794706838659555451487322899738130360252276440089893231367230705908321702362217399088756204206324962290080665238340325014059048110737)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1904773561196340970804077302350549941173870719131669967274756966029646298218930215,93911471983275036317617845481122363978261568266393,31073909396492041102154636983476378,3464769506390290398902472191509584246436046124991603938853473333190812,17039707665120274088873382851348301961787220128,17850679645947489401656219202363555,3723878398533872686337485447333,3109815400085126236027799543974,3783299521305122741461758976168,295010370147117773816504490,1531978879875403529787858181656093956135859559767885232958723552288996236283852890867759194283,232513542888777787467830777369409632193359041571923354313054702705538253332654,1257893375287558382342231793840,233349692191672781339009203,232513542632646774995053369350676465844868814787876495688783961021172494246070,646734919404947560044017433502154575906363782956408311490396954807,640152901175662735875397556771925173886432839493873992037002518712,666480974092802032549877063692842781966156613344011269850580263097,673062992322086856718496940423072183986087556806545589303974699194,3031252380973716833151896597033442582060481662449378467643040803230072041952714939,232513542632646774995053369350676465866649544726847741263442875679722992443580,2608796699880891897277202203645071864584332872069187070752925407469363296121069757,232513542632646774995053369350676465866657521068477169911269359139092737237182,232513542632646774995053369350676465844868150579586232143868504369785255108799,232513542632646774995053369350677001122658564170158206610200039397315485835456,56375556011562765328577,3723877189607782855722345996482,430406665797251917004546243,28383135660394647700310132531759997840652071007469474806057993266379890884,2525685431496448285460955177164,28383405259866943661523444544646248162848187015287197321463492686982324436,2466273990020326920764349259989,229721881895320133060370649,31732093114755835896026,162184315222353895374032518914072781021,3549170796561998046,304675872178476213652300002,631603954388920033909855359428586725712101,28558900509164714169720502517014759,10142324030199653918863712181592305,1904773562742372592405164316695627254846527726672274332439933147318889578172424439,37635645818847963881724,3464741531808479639785799162043930227503733489923666283217882929602813,304682955638128525574447358,3763492480381408787072150282496,232513542632653357616227735703774873105455990806343227543660646873145460302088,422944692671219279320666082715588232639869286114576410551950680347,1904750941246642380759477201720741608379658417245993207136636561799629703422877980,36749301304219057398045,3050424501049752415786249101598,422944692965566190644345538449054026342629086131354175146059800865,252571494337902819915676777259990655269,31436548886215157981480,1862084288445315304944275398956,3783299521305122723869572931886,140912772146013925230102770317686087983,20122368936631224314107737525559600,297422760919513692418056498,422945697007496942651223814471892617233943221954542015343268110645,233350430385732287898362168,35126762546024131371321,31731696813386354172218,37339507038180726317371,27747164064665387049276,37339687186570310459709,28485069849815329579326,36750166096499361030463,287751354254497071139168576,259946208121448173377921345,461828407164722774384025922,454574852247034997724979523,3464762924773918233766151846797413462162003862669044377801647667454276,1257898213499882300444222693701,422939670229692228522796730550983478589671856645116080495356813638,3644649025912980940604503007559,10142413177600879592782470374498632,10385851615280202633383372511420745,10385831787685474004658636735684938,232516303910900047015186392522275211747874576090791140451624091865730147328331,28383337869873906245545272448434769145116165318905224460504890544768852300,28383081740501313497119242760774346554206057412178050777261162614272467278,28383337859994651428197291731730015361573199242565222939881416780160606543,37339687182169042690385,1257898212762012445133373874515,3464736594290226136353137232251059638814811489597172149205995846279509,422944692671279144985671324831739629184030359327224398300793184599,232514095190245211519380237740169650572317884331531603960495768289625335308632,28383230020207982825638113429357325162174762416472374750409808684128837978,10884026937243897532069148304969246812118622557,270825949229279794121285982,3783299521305032704646066970976,29856974723800339790458168640315745,29856974740725743986920746115440994,51628990804592197182698496424999295452548587794297176901198181,4468072241212072295,301058835699517911549026664,308312391463996776758845801,1267801731894731082500184088940,301051014171944261736046958,36602375751213432480111,232513542632646774995053369350676465866657521636424262566917797944785381826928,270825949643597757915373938,79097828780239495008063209820724011380,232515972465251538552730419993764368296532772867410462524613353240843150336375,3723878398533872721526152503673,3464730012271481924047771658601904003890708929418160526012264807309691,1911609144309572031849968476542,3464730012271481912074419450123431317984541458992469674558158199857539,1904772655686734936889521093885554446392016368651650080252790151185362574208573831,51628966284663543328482216514724882753453376781439561205457293,19311151792740029461037665420943760,28383068260532198207725311238302765896083611120020603002923164904510103986,28383324388255067597976687875773838976144819385824122392379028172650750392,15603779028812905707206314811505645924743271036235464343061061822952016440748152365503,3464761279470105475651167296729149981124174085511008509655016602509794,575683852261465178260936562747783007821413453542316622753663508559337270047414244990432516676504937472511]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 877162714603418855459166217953016603833668608694935099668598669298898367895205425509715455422753444482371171207416094226221632646776233963331522519500562576430545731827918903640585821962298276229681615068712032909091453984266822757983580939653293863755333202639739193173196362080928109075307899849515714015496735037871610275832073070364619985825007050656996801869717464637929834358493829755877039583688548731921967329047049431865338874411671994129732461187183639380952259094334427149181980918607705577815823602340947471202431874102211842751156542526319457076885623223244484462869167408548523669522440341075689118764404983647558514964026634183423240022578810701755983409442778463555099648563920883537210158850254111693665811626169878837404128189130714259236404322043447757225703975821480607238708240178638826203826205978461308242299458429111209525125115965299184637186114978659031501343160750742664648409811877655609817703712403442160544973785813202592354235072086640650899754387977696765209393502580661851928662910764579035241377457016799369194131256644709203551502462991330583748952075864963002945548264855819665062866319017168593874478355070954224092261323770211195286683049956022161668582997144849556754162015147334682332442205346855912267060927636977928444749868735411944347939244612818359501911024423728983262699054171124776260513015955710345631304766222813645096508622722574918373488401046373811343260414234607313850028963225744093797659260894395481199524384967419036500093221218267609636682847711600143292521185707827940321247530874446305247085550691523319361125248321990858480960798093090925579827770512413199185671811076263201805788589797481170909789325656944297683617866595619747956376676440147678272292711607236219846325043002574537242289377695344377407528609002965753879638136370781009252612491042677996056100728749000821707060950530359249282754062214658732847399315441364841223264944638923731800176795486567188869974944512353107550822589055991113859512436784269538470878979487801658356872235730277311858988108562770976112146713750393476120992548991082002454510291536912231462475800703926523941874049477789287309357894717756146307456413940000765675656369795971003005716606432044950992840009738910757680897352491429411765940039987233019989704982785202430545318315079985910624380107557457095030706112950500208476179197541764336624514685110743697529203303667618427234396515470442103443626650753928212004658518957456531585402873840131842680752894319850238494141295215280128746640026044827134391480300536888345029041738258471015320704306415592255494826035061762934098122400220564602485639075928979286687257812795281420167489224165695645675537219388486667298155696999269483467844070772509721462230193143301532957496410605602213706358571794152321863191102129534462525039588299942919067437775689891396703355455948097760841309328507811489946566123729475529367189264423441847505338354878874262864221408511329168299733029872376724991821137587136088954023249144788203180616571272968742570414398330765891435321067077985546880935029757300911325693772481934785810202004855758996409499320225993619686409402253809412095696883347883149860682601249101315141216107024835527710156055490679413619002196043909780241653538842486889768517082418359349899046450058902655706087200792155114325292980016634227502705310555123626648016510556979625229916)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2436553755900015486634059866648,10385851615281973592885236000530976,154206675261193696308501428277889606177,1904773562742332152485163590735935254323897197226263807392613983120325279296692778,422945697399953503433480181643424216621773197640708250900228383275,295005647204103772118819376,19797929666754311359293723655840305,10884026937243897532080031589239174628882162243,164843095772086630362388716330688979524,1911601890016730553324172911174,259947093583189105867465287,251482546468226288100483657,222469359995307095705199180,2297839181240535336194228265580,3464731657776554172735010767310836883683935825209596522578365881164402,3464730012271481912074419450150657895833520088048482835689316688503416,15603949482005820848045797102098999338189848003094924108278601893219066512533567742594,28383108708681730981345597698214225492245636850439236881907745620065952409,3464754695844938209427925019838734348905397787751232865981052812173987,28383324396482590997622841165566848186626690559023081620772186474656735909,15603845727770625298960485049742590995829234311105935719593830240377248226760071750313,1904778083441201020463503845518925661607232692989581367886043442724912788883808939,28383054780554646248390750357904021108068396465982815388186075155601466038,3464761276858071014988854617682481848678605082693582955655160504165048,2139382855178826843498389611194,422944692965551213540629353913035393967226488017849145690141401793,6302292201365414686834076958922086097286547644141907911380,35273525725333334172373,3464762924171193855552774433936419578117689455646174404352545043948248,257528946796050267701945051,28383000809649264525763350750814998264102695711021134218965877375379841757,1911601888835922722440712463071,1238062155109366094078000538338,3464762923166857497065845436391352790197112861339386226774961504559854,24340010752750362510993420037792495,28383337879747938170949458570419861064970715286473680397291189245023003483,51628990804592197182698496424999295421115188066423184345703276,301050276302181319259104111,217632328136838525700481942,299847253368544491636302743,51628377713585477114571987683145682201540075144213724076090278,232516193388585513762526941377047656284461156323350775846411952364612736164776,3464748113625841606211465997050878511316946774793788877053567379612647,921982472787590594664987367741756788518799436105786350,18763609859502416787510663194886159143309679441633725506098872469780854741369086850091617809516095199504838823523830073032618714700981237,1164662752506876406102152094126703105465253000106119011521914698581621190347825101723671499498087300775729462305469308569660344511552811614544895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 57321262185999982487465396596990360618664649906237185157310062964074517775415601403685580529335997020579902491244670668488360661122740988462515581610384064813581610603798364873239725951534479189064824519368435750585644967411358978199296452713110765766762117291254661323856753649094825741333804156705429020544722050722966386505099416167112201351556852121969618783623413602984569383636543842581160157746087271180223194105702807001744644618691129804224288674996377154336393461024052747997394547574678364009362025463666054522007862747743296994926872048253254445841124624880867485878924680173073987034017184023057638423650559977972574760238375275520305807924081059249123422266717368201586856609107706344772132848727186015813599374230966227519147423662130294145039621436326823261689066925336710878900170116422473395596642663416070591556688625012651664850830927571729412625439091025869594761526176226243794893804839182885245500818410318072351859517482565490595720145012678736359186685652115583249195896046804355735284155278310626975280344866231304548265343492074391571279559827071680732392102591319798073198329300243649276889389645164143179184620775215660520101992711620918126347424570748583029143623592783958279132529544343269000308292500345201018502822606633545789746170708994133371719514670301302839210500531264610927632314480317392216457429687873284367642415777919320894666720710094452980914009232425528670674714002150380986771877367942887704143776506287139379957351801086024469590125693182295344628936437535186084392378598533720311110791161736564979872270776886177086648699654413657573060488164780011888440707183931046865087677579642760856163319192384678279308271481771522199087602160772212399671860570706020103275348459217031494620814305828313765047456606040454297654155777116073913580384179996118018894147933245793218958783951799226163886858907406384992637715624138148257648186649064199594621521818002630757723039454203317403552955315217565466271587059755421471462809040973178342597146068496866179180725529881028993320440103041475978443705289266909072612148152939728481110173115356000506471072198132551479980135231890619961083999303984889303078495885079137527957939748042293141947602419480998656367587568252341936982846477099424527430760140887164932614677493245810397298339548578847045557592473016916928711468507633853957198969120336008905957940042145250314699774795677848317588096437403836592496908732457292151118492397379344440383252913690501655236941378376733158671768924010074525299565940681165546765835073268050615864473228072515793806899457809582594476868803612965265048291646576947403603420367503524813750102641651115898461825361539218922384791213043498839979342240732045074364321980558839894597920897612203638707872057467284490261330826664505732026413739587104888240977159234620586631970521000943893028722221237085352336988840531354333225272062626969160417723449344026717151901490629542448151262651303371229327645415389536808329367091707584071130993344747485304876484460796279216144408)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1257898212318335824243342091348,204710523389291458094909532870942696534,299840169710733784568505432,51628377713585477159222482729538847205555278047255086683825253,15603942074025434193717034420643422663748291396184728083390703700640195912747766424682,28383337869873906245545273544650205573257645184497612839964792352014771307,85080896363065285325252525538802050157,2416739461273719729719708132462,2297839181092961383599183144055,1257883703437594990024479646843,29856974723800339592255804840256636,18824027328157957710540156440847485,3783299521305122776650426033340,28383391801287781488520357131572873684372294151919986615210583454945551553,20528254825283272717377756636914886,28383270468362135791397792768304082456712249034353763991577219304128947399,51628966284663543328482216514724882753453376781439561205458125,2505823989353699598325020271824,691534197289249229637114900060025834218839,232514647329994095190729497585531026680502331949336394600176401357372139152751,6302292201365414686834076958922054663148229545607115842933,1257893376615039324939317618041,84415389364680805607074517873792263547,422939670229692228522350677535388906965053863844870988882353071484,37634672962157171811710,299840169314399425172874625,1241493646080764595533048503130544547865988,270830672514492581113636230,2297893587181972508024955381130,3819448341754455436,1822452069906255648382513882509,3724005336778148101696511550862,2456291878458515397782695323023,25475964284228668315058909844972944,280497946928776286155482515,2139382853850535149608378738068,297423793991242609478182293,85080734143383199721626390246577939863,153839996592409789435990888386031897912509190677913,299844891680778949317240218,19797890041791246993900453969012123,2466271569954772120498770584988,279289906697023172663289246,279290349526967332749223327,2287946543324916370087401498021,295009337021345648611599782,265991427100954325498570151,28383337883038344683897110357980782282878741792157546492750536087887586730,253901431413351854534927788,2495990595001978371718526412206,259947536305046874896704943,18824057038719933631408865756587440,276872497851709278186153393,232516856104524391580379560184724624509900080752270943640093720629294908482995,422939670229692228888350611191477956071079374275691022036791371193,2268149173217463502580470621627,1911609144309554017451727431101,2060165572996939028769177806270,205376111140952779758549567686084011461,85080734143383199721572292067951683014,85080896155065975120181635654026569161,2416735833167969238120587765195,2047290268588636417399457410917599030322637,31436729082983253714382,379621450331966111025309138,696982703574049205384822085774369082189273,1254941987336976771421323889976928524874351016824387119502703696979042835539432982458932176351,3107085868013392952722861475085382753315968665440014584624611780055308537638210353114277367503258573466590213084139005424,1916589932702281787580811472658743474038257,422940675399761210738192595509587036434032529590297785073929725430,6302292203923354778938796244260036091228905123921389856250,1137489655947005962603442093672295150264764823556761084,422944491926656180589865359035627641883539658803488950385477330430,504140809734245327666849279]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2262736732125363061833800171321680641548003846102140413985526921729044670424795758841784062301019278174735118268882207192926197698715251037961372076777964649168842526261808964422807190357586542805933550083754260329965920206506218239532556634514069633995343633201784071926959549123941252947385860023351082200226395013655136858322616251989737445922075533854931016349049240402804669925237157611451920849900296160120717549697101724434274083340562808519140158567335666727842300462713311168600954457024347890836320189422016756719526763883304252868990227631920627889602641946376965971433011351333731438915843622349072639512935950852168125311284884195840844408567915382314944307501435788313568488862671375889204866027769472845345627736215038352441689183579763728562929447455161483646620850104551453382478666637475666366584760448113051525791306045342456978749782075225569024203854116341839960323582795174025245156709869804714982729322457048831865110822821708110512567811030570646400859824169336038306044605051497620786241804445753125123008042838013043547878520443849470310964636423849315172291073414855149793853150968915198980331854962220011332006707042925797350003211530120763246286520500514274648507878134595517347590973488139971136351648256555371546222514350447826953346402125553068345405918311251837641298542609793613113425491718886505386504064879439770589346626096848773326904154669500915461539495733958740539325853599814523638315793973678932323580572364057460501693023826152286261832354338509761780872809798908317621754365014203684484729944475280415485818290667943215315625818901677070727592687349338091453865002426797085088438909816120793251120942544582576898806902700044522748704805120380782436890571842584713487948508155528700089907189449432628361706940240406099690830661441382456226405843233924886656795754436217540596527415577396750040443159588646129585819939655321031494570758587678970113534942860921804009628010411078865771404583894549222807322431457210259611677366057626370854079968043286721372445879805494055775974407702534719767552257185379351407826045890925034623066107760135254485529561402094718543991827540886557492550772808681277264875280319075837400489453401064510155239667713583338211573723683012959378987680791533793133780758438041909674083922761058057236798260221910605707491177790961183732027014255134483141171382118518020560484372647240766292104554567689935000743761917092488007091950392904086307186261593010156299632983983784513454213450349495434485772257770485232728912414716456778938141204693498094553733604873669214380349660155419002051108196943318004650969093222557620064957595510070767753877332557288245711024777655702317705660502813877508367237949155733942987126261787753229768099292752544964876395406380937100816483235537480926432692660314316575659441281877954461887591892507754644836826546283629937120010420363961177341199557627936763639505244336764405715970752216114477971261148010641088003003830687783576534315322305764914885289832246126787038950069755242279219598830795617874353888015970377023371045571737225754918384264814203081346641310066016693)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51628966284663543328476762691446861016167512296834277804615249,51628770125234312494702900799693553581655811540942296148518492,422944491803963746946881672642086212389852233706739727879007118958,3464721778521638736055096616565422105141852575726646041188895567390324,422939670229692228522841332042711796072709888497392138457514780413,28383418766169957852153665278449535264621146048520315448211284559209441212,6302379014197608959910330976465946419962805923292546246590,575683852394943982229027629301380105893424475888580736504563866887717079466052193225920092592228975192047,1904750941246642380760481832333344373426471777605818590519310609141701423139071999]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8457234623763052897847158637890549989187745606759251173647858293060286334917879238560571994338248150549114020826158063057276465240666374330572647835360444197984765793074160431839693526913603971577977421563765180236449827462473938731236634388145583003003384402068744749148187029237278245836120442235405246137160104553894660678486490315718831607585755452342703755628049398898167147552639350296274221139617725399739799600038770210501047787261888954938543052323425280396877350349761983396949596942063394101720008006838189605801624501027946272058083362235460621545946128465220675497584878309797899859090726798887238666496127227806911246937439237729329670127027579350455216402686821071633133505264720208968297385069985834894880539779059222105858227779416801085712531214133509837716760299522200559890834956124775264270777424261107140393701430097688149713273130357990058764836959305185580012320877537077992827683109540841804850048947504242790165603087177578023299099052846743265015781765503472820344976831971716692785961282729798962627386041529667763292273603324782251159398743551325132291188204121946764742662430924834252967683126120679442917814798160600678809443892829321561923148752487830754805280135539779727459539403968457683746029308408471435314600369755475710227510934227308199869567963979560788816867773616748943541189900790191287429927756411038920455221598376579301318843060599393726125531095080846197605353516569785097612579915169529888644764052197064573306630538802561999327948680347207938657776046682025045864545864445763665731492561463657408301195704602905131808514585024635195088411345079533058819727897008254936809390874437955742677275778445481158707970851357540111370943622105279036693853265076539241097002703724638673160024753686004701031349684065983955636020628918022547796616689149260533287839587075352067961123289386071087216451390759246607466692954299669285731455086840132852296503551571374193540384913817651681655747300730349450020190980348510843821218730466729541738077556590585006418371403799742896959085736106361552980219946739584095959020130745947641987042721920912976263113586302570983148094079111700977833135786841105920171633437806640906619835858528300578111812037320888894680291327006097699547817538919640493535852093125622405905575859819661488419265305169628056683229418996090950660586807054146589289071147966324183860225190012942950326739962251655043311483706784916216678526290865781456681816167589398167467812599138175004094883022501901441926138070292134968009845763782635712855698045650458451813395088431806846752171254225712613887807778345948823466018689350811712003467063555182716707928857114606793445011694177172354337589539277652819767793065040950967613000019090522740315839421930731296423619462170789448147232750852582747883996747705612096303899845392847015066454728687093548414)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [232516745824869131619578886812049189471173347112404661509486378566798814914575,51629088884306812599585431359209033040901167805505211106338835,51628377713585477114544760441331653667749703781417024508635159,1911606725719900910056115054659,6302292201365414686834076796365664970951457173888645179624,6302379014197608959910330976446103105655468167794534885610,422939670229692228888350545845298832329578404492001236305485998446,422939670229692228888350545845297047338864650323865093105896368613,127826886267788392825894861394186425327179426490369672785877647577175559566750169547647480,1552349240974563010891402239411428745411768406570478666978362171956935119176198519496802281983]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 66416287128221393067460266224229615688842753383964694079993852593000110288452884028310435399341985789609597023965630774980587981226549507173413451973386496029837910945364856831831675587658932719585059414867035186353084208588331193724014976832346748946136561588000524013700695032353066273310700411689000462590496687476974359364886267090185851056363976718585525581279443955355649182177525903457270557152233286677514181763763760138780408716613727679743208219134355467918336930821828413559092034497203514614014174650426724948594967856983772049098857400069637704267600559651592432156752890228870323310190119983085014344223349521052810452161669960240693968872597433163200663157083978158320014088930549446997009459617706751048730788961336095056908753434519220266642590675574826399164177997711097808888375246574914112650725924288467395335610961576316888395346118288999145572526905526315255473175988168523499335791512360030470534773739156483509624178238229339909965144947593331374147613497634795532878857044501706673058490711552953989905254892153805470857525751524124161550842012008816437633677294619576729323760485944804664982427217061335770736577202509779555426448472644649628486267280477612820468853619683350778026798670709912123933268634323592743051276628151811830998303705308126852089187071773591542339248472982601184765919707791231012594662626682103489426028107193975911769467144485774610480620403762951164746134620537816207420886297494214198758910290748977079957780722365616711021415371892542934791904851123294598816532961465615602638285702488404940429196999715167330985333162631426505783758175110850132422913909543921195024268114108698184186738798038288652570843965365960211345563569227851532231789733468989160592421446966709878973145087503027168068755458467535095581746744599259228300296031356537534708346614210262340974289201748323317505852281561104349691777412375454328964833240947652953407312458656247131320950759924110978353029449495893497627899566982456492668026560361801062476269076176437644267557654995177057671379836586712069515412485043967404046574113859770731002510683414261646569609573679961957009202899141785934518113976094014317734811300079686869712698792511584840631405184123428189695135749618039682710068622093012791999516012145016089096426529464130624407899960798048086547487781552337066964224094538552238167295573860752299867898937648137132560581661862337050299342675121967250234829525569525916024283647202147946846771638001165513826712107657441277948490897427401866972596729319971815685901493520017437323236700384042950149089303499423259217342149500940127401639283417935010640465963806177102168008292182283882971043859230551906859094256405567670487589961321683416453258273904604638855326260693340413872505025597952052715207761861425695934583415101290425324443132678604514428186367202452188054488)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [275661653156333624854227738,34535655960183509003035,30107680711777067641628,640152901175662735875397556771925173886432839493982113615652727583,666480974092802032549877063692842781966156613344119391429230471968,163510703383652418382148109888631778088,28383000809649264525763350750814998272078712683223865052656109244395957044,28383000809649264525763350750814998274738466927304341734964256577332456247,28383000809649264525763350750815063613605781759052515455238569514625149752,3464721778521638736055096527199096467785953769942325977308864163490624,28383000809649264525763350750814998274738466996633821114125665971731704641,232513542632646774995053369350676465866654198404036841517311735954425711307588,30586943388243852857990029369289547,51628377770457986588110882968252120462539178356360035291114370,301050276248127121098681220,3120134565952880216267691673449434938302297187937916382858668800386891752261069701,22828264234593563225684436882378070892927938100217062157717963162560182461396590668682,6302292201365414686834076958922086097286691878077776440204,15603942082169274498901822248662768525173882261837137895637201877381972291017646713746,24339961177118580614623372737948563,51628524925955447460556864765773603561899652934207953127779220,51628524925955447460556864765773603561897586898871697657998229,51628524925955447460556864765773603569154683591421624940145558,51628524925955447460556864765773603561900243230018311833430935,34683500108955326229400,34683752310534458977177,34093276356190658505626,30256281531265033841563,34093528557769791253404,32322316867520503622557,36749337333016076430238,36749391376205698673567,233349692479940542497467296,301058836402119036642306977,3644649025913052998198540938146,6302364048420842691464448570733259405224684646543306173347,6302292201365414686838065454225636869960504033068986051492,3464769509805033739956382795109461014440764454154388357570012514790309,10385851606819492837555239128574886,10304612958345951031786379854621607,249913362864823781420832196868780633000,2786699488504505028417314676695093720719036840250640705530162402222344446271073193,696981374102783355931824569079836967971754,3464731657776554193689656180254997729402186468309921415898568368499627,28383230031732741685367844907634874534361341661838996159551819559707519922,3763492480380958365525487561651,153552027870888401300794292,1904750941246642380759477250850399058253609089094985205013209920072143300027263935,422939670229692228522350677536719027406668381019839534020076776418,232513542632650066607113093291690429329945265482695740035153142185962207882213,3464769505385954037422387796033102669377718249392462162704493922659312,15603934648854288490256661892907355045323129233919741402934016299708376590711935740927]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4129839419767714004270218650859938289764907522471542189536912896005428531700824987266393754954220760097603268769177369629507789979515831400617615761418031056666900259860434167882146820512219002765669833878848907922327174520874743110315438226813054359091985610074456530438960753768361530411716900900661598137073696964214170759037093948856351493847036074723013322217661139898307790820922664984405483389944828722306982650813301226848012942600224967948887531755116808369409026949334109951506583636957393455840795756051171969427118335711977034901951798174482526056519670454603107970293979116700803777005814920473738209049298648749894976772202307705841913571954942369613132316155005930699749107421608772258075220978597874022447116189315818927205877535609295993148456212786522299597924309556182686499191549662338417964225505532848430347792865735679707238385807860541180519916368150819768057301111547413788082269881784572365945808494391223510131591975628101667576479138697282904114329074435202724968601028320886265998309441674162144702132731531120754609788247836623454988996149913574630478280471937411361758747629794034377994111640814439898002229410619197654948624291061530184677652258122988656655847193324744261099245482990764986588232566113324407628829749134372118740245602033406556961179908548283202034223391145012211956428566896221306052553255883765870324347757149992461336280223937167824880952903225600469342123705916417495172177631818039472479572479826092892944890195679092701258204847897727215009537047172849661165742816292428174466514103958612097915340814316822472734920244623184253410444952260259967161655390289224809917836131287163871166677880392711274400344236281437076021146686044253645851216169866638131353175865137908322701826044260544830100204074388576573427827578347018316056474148074578652936884905654742898060537652255202434135427647588661617232429919442556294859400095247525228819741393549359094120230230557489296322672452035001825407074653210153313927385651426624102390860253381330667600151870830347885526875307556196460761960521033478303775188420663298121409055908250005205438547807243664972595699608623714533925912801901272460922027175648185703976721668879105764184901009970162720105176316138623879652448146840535462394900300096497888722608167610748676589053122175989014604979595412892172296357946052073587517046708479829047163675897974162478147253494588628662452466520628984299163865654745697824990684892897008468512152917786880395905654825083171413509192450564206924762872341470149368082211500448444505476814027874875756972134649683406173583934123780538578009147214687387692356515983370915470944920494931210816042254425763843295153971495808102556095595727882889569647875372531427342401694703925815312760308273359204254388229774346941796833880926895759723977811129948823986411097954665750784853206850984111062897979598157032474316947288215557724238695106764533761753907374178901482696096031083982695045936925529747940186166398523623669852373029229625432843823752434433998359832392468414480238526070508336230109916486432991688604272645253576668976386074841094233582343137162953589)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3763488853161065929439658781836,10304583293725074879822020492635329,422944692671219279320666082715588070271628344968617659112266935557,10304662544862787635142154567593223,3464731657776210893735318443730051758105325036841441601475614866845021,463037331867347935726841182,51628377713585477114544760441331653667749703781417024509717867,12550178778022440647492807873314151091817121928703564341303605437052157716424723401799997665652076,1822460533715320677872888360301,3464769504380857621019065660137333692294402221580836314066571498892795,3464769504380857621019065660137335023956425827567730681482349817114110,1916589932702281787580811508687540493004287]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 29593448673185383793464579810254206273264426475307641858159802520355000276801396664944399427481418329520165799440012674643203644064230242605132293721351815078856067519551976781765428173794988101699909179143284929470337306729195957293312627020610920362940412087252381690477769090907207307302642580415892299972477023876275055170687353823842332109842408569279534823755494107817237736369305387825206018234070820456900340563965362939174280552671271522097787667010620855182679915592860293375894629396311664705478156296871146582276855160277384817586091585557693612221579444312779633348698961272896073269195959582354007739799146492002811212027519884430473842223662859177600555834468015212899772343495552681913124340772064569917693680435570960335590124600704805970332234578516643973149012809821665388790321208953034314193491345644498492100341001591741189765909234605858480831644163471361291651831095601394890617093695450913451053599327109038741245500096295732845552865316422425491755573522539162249249560205836812528068433907049597971744228352078358938666651945661633592293145501183546414558481253069448350530405907180839642491283417197933193570743511741420870937205603277478620742549623747462895569651399045298465133577019479180816044501325094578710756720102476820181999281722201828246625526855433517724449734920036445160981438965042894700328552120887897015763811983910832957510718189346084319910350005870583527828774812450680254741446941969884658546298502264858649116445589295974007039205089087054270739181185576505780415673553442267280848629142151641322615795830303538773294416877530470103277615840283235622172734861824290003624270632030029580754589780684978790297682941556960274144986988870616441366552561450424825393187923305515368961743981886255260899568318032750491173095192797899694958028044109928441289145297140867197706620408605410282614508291668197992717287959582815926199676930865366399828803004142997680012916020594866912741962574546229799413912462295382728839161010974938033668215409674898693941011215104802010042306793142039951731414033018999153063842178790473517832459327652448740933525048940258108890786901789529816368349830179443214622661395271430312882726786747826997287639319044989019626301289561568091911997607061204078550296170119806076930098735941411149207177708171292020589346219908671469143183308827431252500250001553231342478910316825558931825948231832082331231583826731973183631032481871962909689366817883665252880306263617482575721845683926206702961194004627225067292146959976030537516002194279909704092635058495475266230448680302727767038526406451879339117613278407020404508232357815350243118540795838701735605769133735642277038754660173796148406081061129638299567118610262085754216137313780557978699731151604303468321729136360159954871873447964381807044598747197695380875919780778393063982037499862733187800880743646610024979021521770701855096135911702997238772)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51629088884306812599585438670774306242084535593399733676420628,51628377713585477114577432201016417216953717277708640354315805,34535655960184314310178,23192514651885887426481835989907480687923433967691529469315700921269687522589502877225,51628377713585477114610099308727605162905498911003946597494314,6302361055265801686321671591363461787839388286579270495788,422945496238413913804933351032189486643272725391621393606602141301,51628377713585477114544758447489719405451084017741920723545772,85080896392775852466333774888106897072,2971186667128732985179490135731,51628868204948928000809151411352762426813912095850802319732404,422945496630732772266600904217774397999091696577350953023887912702,3109815400085126236027799711487,422944692818431650387718142193251497075966045178340200058314829571,515094554819251076671619898897566535507744913705830044001158442756,253228319048638126180440218127293558538,422939670229692228522841332042711796072700209121715667597884927758,6302292201365414686834076958922054664920089758600791338840,51628500406019120098269275578202283755636142520430215648522074,422944692818431650386826074271690199077734450771903816696528645979,51628990831541923248567201107753133267596952259530383898718045,6302352075799429676707743619801805968020023308942172237663,1904778086202250097731396040710162428571278762911288561851351596215760809973002085,232516856104514512326028099828262942027610803681296717527486655769093753712491,20851555129871551927647895844171632,297423793991242603572080497,6302367041576195945153626025534492982758144585691412311922,35273525723131891068787,6302379014197608959910331950120642594548641607090804371316,18823967907038138227804587121979257,6302292201365414686840723910197369435275671730117470859131,51628377713585477114544760441331723012943642696161114830679933,3464757985848956384550488293078003490191641648836095691142093551710079,15603867952613428002787427883899046856908217090882829918362760148884182017722262400897,422944090265704901803859144196140483491124638754843306886874541957,51628377713585477114544757117855827836827543170557048068517766,10304702135972683361238519361875867,84416120086082918526285916394553651103,1904776274631653284591071378686598553082349461209560456351676183363317001413210048,28383378306502897807822696883905267489061596065257820463773378291682258884,51628377713585477114544757117855827823521389909143707687071695,3464731657776210893733856808206567937344500818766237538641465622933457,51628990804592197182698496424918165782698809524492408211124183,3464767863898741826863821329918822684423940013264760127804755517124589,232515309897613765793109838300904556057407675599782596468096710388109008089073,70273840997174468227822987221366554637966780305692029068367281183760343421425630587697405908477030399]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2034168621136480115572229374567362188124747629846279518485818029443219355941170043408731830184186673203393470264003848444017529415505970803022056351253700715182471309163771273348133316037768252609339649366353360111504657877994715650332793839151242518596356902577660563727130000249696957098252708589492614222265679860250528118159690471076303562404035671151961633213449293437108415679124205988615625517592975580911892479250904918904746372552161363966928345125333701886904091272715128299784309454933721271280275243817700330350867924832401869553120906305558598841721529605305284736947687176353717509460924596110580701919697158264919664229793740530013454627955138138021291043787482615003962623687956579838841102607978309196749135011278463228300727434866444275770157553132989753335299925979056955751178266612191275153967349249399976102150770237712466606778980906513884307365176065455141655424649717588174834329285031666760899254382259558407705546461476802108526599754247632776462149237746090167312297956126643111454806011747075390560361801641582039819841785719172221362054149738028704282289122296849387080875618271602637412002411435345781016875445229831517406587999333044764645002278777018102973397778502395281622329414975246829283615516851855759359130187030588582332602472307280867218782014983634063522075255450020283819959194122197776787920924830688798072227114116480169270172177125578605498482013103607668393924638346059376838558353908168410253864709398742672992302199029879418493668439647285191159296909197640587761448677120463623470300393769698601596648762155125490123914565061771389640460919630177303586060871920142084337227531283071097870806098616866006667324419845287589694549229931484848182082719733458912801402649894110650406837593318485666480641119513579211271400065185179686264934069553100533655502905325467559301885596975878370731597967387477554872686936907165100366531444784091821440060148459693703947189689298705215937153369381854419906326320725330577264947516849431947914266647824396623066618431593965760637782040361673783182338481447987489711334569813859968915615846593248103280609283556609394719378432006744206238163417709216962394915649368106317536140780971549545181548618568754073917297788438565903350937938055618798922174952238442199462195155563796287331949213501045188854033021766362833088782904132688406455281771955471842722521896914163283974542825706047777022850610590301741842476945019685615809557100005243809940756780788406856608082640264401839580571307342577647640759650971236946470193436207766873149777138710023636092194114929522998045642187443381403930275151324425620027319510854191082672771492104160991749842496498513149410882217969720716521023043915233078706095949617616226096891642917903765144772594894368785460000012421963386236558564564818638181486574047457048301669550580386975846222110322399884946198922380143918959127973489131133930671132866274986781675928895865832972199770872751273019945419698065517780978453925036837127900232719583523135310853324896943864973684730920335278579810951891500295507665865077333446721254172437389577818104)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302367041576195945153625051869893284020850772032227651769,28383378341058493045668424334695000875318787432684343063700811939329618115,310731423965091317998465292,28383405259861319255756921457246947326294963505947678351880547093687218448,6302385000508315467288683938759021222020879346330508734825,28383337892911974629519105446024123713369173481971138249993647427742347636,422940474458853099471192850403962421337052355264642688637394497914,3109858921414632362676747088251,51629064364378158745363697625575468997539623223965873635012988,422940474458853099471192785061770170623281575812779468789715841405,24989077542822864854470062235627902,275660765694750343681978751,3464771154907979161709548623576251770200083424292928027113931895222662,1350395305665283495510594019418558080528811,28383081740501313497119242760774308440586389918453550842933935917816361406,51629064364378158745363697625494042249888810592169018751463895,51628377713585477114544757117936957475242149852261634509386223,15603942081262439771046005625501966812514098756446211166214614378631309434633623220725,70273707477606405992752057147749592704903433370523577207181183541117516849295473299291847464626434559]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 52779619603569383751074851252252245157651788362322840068900082161294394575827812975544727555440626346564489511237635920339996333559612333209052986960273490916729253460889157578846975158130790129808115318630595111192424386710925569834706642491549903210221916279194139028983942942615684643149236370148954985862476338998343928749160541570091278122103882489010257042127585979507028862396935116389429209139401940034607596820911365220963122363096575151124483349443080017248770920944340959597321190417146736321188629168003307289862654084385491963027063139967737461677973688996525680689863379428404166030397453247628281189846372755232615135476775007228375407248511420129351905494069286235427498277228556729970942947182333901565615268379971551932707217435931750806245730847432817725371474327881673530779537790977879216195509074174015202980818749499825140803923567576322868132849524155793811065264105013398484663497599813131772047492011558701463241901214912476937350236612597227650288614729370739719969873686256152113369969096193750039979376094948995578735862417436471611715431062016925029330111957419989552534097822192053951225165324002233769877910153179010002651890007868098168366483482531600492705630686814417784909222483590905477833527374016740226391239011433243559103715820320600286256334174038425415827881998830020122660273126748100817278075565860674573692990413893103342991103470047918071974857367722645013913294815214838639733747666515316428194863347090459913894515559163583931613835975513129808433031943202744450635476670694254469814827223902081142249986549443909757543046320016747397373247433186746436480934635290548548026084616309489742157366725070698155551661581416137333064034459065048280392888615788800291651399532083992951511081655679179331899714744801440526822654246626591061809631392380549121323212221295240068241618967286811898880176712832568883596061919876501813951052100999174359893270178399589655964149789363800632559831887049876521807844763499784635529803134748943965716994567545525815462029816088877470302395380402531044971605201089242022866092595397472745639534704860061608229637026506386577731496961206201325301295225883125620407207303753723446958501948058555843095867512636258720271271520274261702431360063497389206968859678316964334749092189873996274711460991769403094118292274769068545410507636809885761023578809406694438817916108841728700268707661385146953538480899661972962549722562503071099000529946707393681224749251543064028808051929522101804704538415401801631845530278560238028549751665629420682602311977448375492513297710139688333103199154064830590224826143084608026507474119143041194679945954245210728667387803720863767575139807995729473847562815211295997530709022510598227158516119896293249771660548490337833012860169268835483553835041152049167919039770285508190089186305172898998928041931099081567718517742077676892951385659373172182850250667097097)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93911471983275036317617845481122363978261569221494]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 375 s17 12800 (Replay.Compact.unpack 375 12800 644253865150452441999863038702457895415614801890721252333753196824129729646799553223456888710991011741880809893876783531316274891347557429870659426464975117677558669262871251122185497232424269122589959375863805173065280532284806394508464921668516207894512409847914853328057055304530946371852631098265408418851385597734851602763622394076447589589115820670068163136234220198622933194997623212498792810237444504326007588898726163617054427513079493327219230899625619307098601868839263922238939583978568284940392153379716202301705499529364137455024493092108779487669852280706235442011919220415061116746389551337105829936658702387838874406887838141739456994218977136568557826357054231572303041479288680603551743405731455929880299069660543090724588955075168815301195381327195063446584323418987435177234418689524447867744022652428016562062922024284724870435759420968356175372813488786172639109078623188594887526956532537347138932640774388845407902104614098159093394516635742980884875313605851654647074049528518857707683050848035718824907302661806865834582358550432196147970001024258413558671268601427164783304203132948626789900840507329141646591591143290529874102963349642556779515192255680727116054208069842953795596744848143188399936264977538363078549449125939146834261850795790737829104905779242243165759833504376474438624137335531327135657371216816604440913228944881091398157764029939296474005794352933290557124128008003272904909185729689803800792952271513991395080129180853673095875238596898170684483201468192556546344165833692170529397003473371561231172570771275908424604951817652950093872582591514539023849405620631264420496927700805188095811309916072627547627051884203320366982797328955780992865617751828837423354428987940997658686299198346018965194780808767152061081518920924822256184083899234027585683765367026398915772688560526478929776914784284101086963576964475064241442311205443206539489749753856531302116151626131950772917395564873968263158105822271136463241507634980915117785020299131608320997522206381544853995299374038464429189744943611170719547411948749270801120134746330814009163637018101279161251460611505242299391696432245219940080873542416588280415499365786424201487469718377764838309758674918012988548963111057708807587893946307916777208)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526957153710230062337291788390404708851094962905694341169152 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13174
  rw [show get s18 13174 = 231584178501592337526957153710230062337291788390404708851094962905694341169152 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have bit11 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337526957153710230062337291788390404708851094962905694341169152 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=113 ∨ i=127 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526957153710230062337291788390404708851094962905694341169152 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526957153710230062337291788390404708851094962905694341169152 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526957153710230062337291788390404708851094962905694341169152 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=113 ∨ i.val=127 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
