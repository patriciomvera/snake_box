import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 112711552868493))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 44532435656713)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 97317584773263)) (.fork (leaf 97316510998665) (leaf 114908697043081))) (.fork (.fork (leaf 114910844559497) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 14844950634499))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 46731190542357) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007049) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 8043492070650799079562))) (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 51129505521691) (leaf 51129237069837)))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 105014166282391)) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 122608365592727) (leaf 122608365592719)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749213))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671490523280))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 23642117529603))))) (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528088969251) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 125905424130211) (leaf 99517413499043))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 125906229469349))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239321546787) (leaf 30239724216359))) (.fork (.fork (leaf 56628540153895) (leaf 56628540203047)) (.fork (leaf 127005338443943) (leaf 127005338427555))))) (.fork (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 1384489)) (.fork (leaf 57727112241189) (leaf 57727649128487))) (.fork (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 8560081976655523119240)) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 58827831877675) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532267569981440010) (leaf 96218878664867))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 33538393350181) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125925) (leaf 103915728511141))) (.fork (.fork (leaf 130304812916909) (leaf 103915460010125)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 97318524510375))) (.fork (.fork (leaf 131403519221931) (leaf 131403519221927)) (.fork (leaf 131404458746023) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622125))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 62125695688745)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 35737416605737) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945)))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 132503030800529))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213615283)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 101716973658265) (leaf 136901614280857))) (.fork (.fork (leaf 9150449853405433495704) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (leaf 35738222026781))))) (.fork (.fork (.fork (.fork (leaf 68723839311931) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223))))) (.fork (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412670170696942895236) (leaf 70)) (.fork (leaf 198) (leaf 6912811079))) (.fork (.fork (leaf 6912925767) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 44535120453641)) (.fork (leaf 57730333745223) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181262859)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 132506252353741) (leaf 123709085556881))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605361344659)))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 121510599237829) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 121510733439179)) (.fork (leaf 138003542139083) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 122610245099679) (leaf 140202699612319))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332690018337))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416)) (.fork (leaf 141302345490653) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345474209) (leaf 141302345441489))) (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 1859683) (leaf 63228697403427))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 128108474179749)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 57731273252903))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 132506789159081) (leaf 9150666052579048063144))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 138004616011979)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 68726792478765))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 132507057627309))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090799) (leaf 132507192058031))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 70926084202545) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419347153))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 16577896691))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956299961))) (.fork (.fork (leaf 141303956185273) (leaf 136904835801273)) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696187)) (.fork (leaf 67627683373115) (leaf 139105067229419))))) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224719069) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482761497348356702400) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3211529))) (.fork (.fork (leaf 3211535) (leaf 3408145)) (.fork (leaf 3227927) (leaf 3326231))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3391773)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3375401)) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3359023))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3178861)))) (.fork (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3539321)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 90119) (leaf 1105931)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11543085063))))) (.fork (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1695751)))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 9663807499)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 647179) (leaf 1695755))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 123154966773776))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))))) (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956)))) (.fork (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 100067235512366) (leaf 102266258800686))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 102266795671606) (leaf 12214460470)))) (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 131953610063926) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))))) (.fork (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15302516836)))) (.fork (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 131956697071716))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 0 [3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81367350284298,151736094461963,310099059052556,327691245096973,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,59379802542102,340888606314519,340889143185432,464034445496345,393666775060506,464035519238171,85771840229404,94567933251613,94568470122526,367281180872735,376077273894944,393669459939361,376077810765858,393669996810275,499223113076772,393671070552101,499224186818598,27651248167,27651706920,55572729898,57720213547,62015180844,53959954477,62015377454,62015639599,57718050864,62013018161,230917039886387,178140479787060,230921334984757,459649822396470,442056560644153,512430675628090,477242006474811,512426378563644,28722958397,398961164933269543421546559,58794086464,63089053761,55033827394,63089512515,63086891076,34536232497912903700550,169343313154119,239718501879880,204529832726601,459650896138314,521224621297739,459650894303308,486039175204941,521223547293774,450852653797455,521227842523216,486039173369937,521223545458770,25503961172,29798928470,21206896728,56109797466,59867893852,64162861150,55570829408,32174977212080062009441,208931102888034,195736424386659,208930563919972,490440443531365,477245765029990,472846644777063,543216462696552,208932176760937,204533591281770,208931637792875,486042933760108,552014168559725,486042931925102,490440978436207,481642737930352,552013629591665,244119770468466,230925091967091,244119231500404,512434434576501,525629111111798,512434432610423,525628574109816,508035312357497,543222907768954,525628572143739,543220758188156,244120844341373,239722258862206,244120305373311,525630184984704,552018464051329,521231599505538,525629647851651,516831405510788,552017925083269,31947657350,33021399175,31408623752,33021464713,31946543243,31945494668,33020809357,33020285070,33019236495,26576785552,66311590033,67385331858,65774129299,65773605012,65772556437,66311000214,66310475927,66309427352,67384742041,67384217754,67383169179,60941766812,60940718237,56645750942,302267762492004626020765855,274910391472288,266113224183969,266113223659682,274909317206179,274909316681892,547622564827301,547622564303014,547622563254439,556418657849512,556418657325225,556418656276650,538822176313515,538822175264940,538817880297645,279308438048942,266113761120431,266113760596144,266113759547569,279307900653746,279307900129459,279307899080884,261711418069173,261707123101878,560817778692279,547623101763768,547623101239481,560817241297082,560817240772795,279309511921852,274910928015549,274910927491262,274910926442687,279308974526656,279308972953793,270504289996994,556420268658883,556420268134596,556420267086021,560818313597126,552017925607623,552013630640328,30507002302834934255472677865918667,379611858025047785011482829,25962752060549764298613802255945935,25962752060549764190503218990452945,3723878398533908715133967536339,35421856170492501987541,33945864616760112255192,33946116849130403926235,35421892403824187412702,374793864665728548109258978,295012731564574974149791972,2525699939344351588941450088678,25962752021863400147132925538177255,25962752079892577304352679485509866,27451673835331179581677,295005647204103767823323376,25962752021863695240977312612389105,311907879299243541086212339,23909610725211147210996,2416152822,4026765560,6174249209,10469216506,36780085500,38390698238,40538181888,44833149186,3490025732,4026896646,7248122120,11543089418,37853958412,38390829326,41612054800,45907022098,129757137703187,120959970414868,120959969890581,129756063437078,129756062912791,411265941475608,398071264547097,398071264022810,411265404080411,411265403556124,391706724319651455163306269,31289353326164871090462,33650536567599693697311,33650680682787769553184,394124871286943072905269537,33945864629959086248226,472847183614243,481643276636452,468448598135077,481643813507366,481642737668391,222127925072168,508035851194665,516831944216874,503637265715499,508035312226605,2525699939344351588937154498862,229719520423821942130184496,110874169649,86178107698,220047817025446136090661171,257527913381994995692802357,2079954478262363281442927644982,2079965361398734984301899256119,3179184782133857213496648732986,3109892780192054758674024436027,111947911485,110876397887,20203726429766389912307142815322437,114094936390,4209126706414113260082641113415,461828554846805744978694473,473913975381508598435877194,2367220645020199975997378335052,2060145022143449308805405741389,2476152119350389026210031046991,2476177510334592010144664064336,116241895761,116243075410,301056917940763964056211796,291385511383846930658562390,36750364204313750999384,461828554846805749273661786,295010370147117758516138332,278084965896596592349352286,3268312835528038054057002471776,291386101679666085457367394,126291426936989628764777006963582243173,102823137639,116242747755,30830500685095895032031022117589357,2416750342639168027681126224238,102286266735,113023684976,102284235121,110874038642,101210362227,30550979072081988686198,102284431735,3773395991840173693419877044600,696981374102783336584288512231770890441081,113021522298,110337495419,696979375635865440794415236090395668844925,1862087914042038434918423728511,478750269027835068952154496,3723878398533872666537954611585,3819501137640591747,301058098658518453699350917,3070237586602510439716137668998,2198811231504886504404969623944,113022505353,27747218134252147839371,3783299521305122794240196153741,470287788290532664729211281,67797605706495997883648211980384342422,3070244840157428127491185906071,2416744297419774144189433155992,85080896402656397139494066357909393820,302266581756288517379789213,105505788318,461828407236833154376339871,3763492480381354750471275680160,111948763553,301056475002715806500065699,10304702166201142054406405964435881,102286004651,37192671763905632932269,111950074286,3793203041324257920268678074800,3783299521305122734857978089905,3525797111177821447951515521458,102820712884,2228539926482603772240298643893,284125610047548079492993463,3723878399419406515654096589240,2357267556681259363553881133497,1881880445346907620353327534522,101211345339,46773449806549502104435078530350984275945695023552,281711300074929634634568132,1733320387077744279796490441158,297430878405763610013012423,3169281252668854067275066937800,10304078169458791172989369094705609,114094805450,101209903563,696981374102783336584288512231770889916877,696981373615767788967665741560503438676430,302266581756288516842918351,36602664210315653419473,30830530399284500837764638853992914,2357267558304590876233798455763,86177976788,301058836456188620449812950,70456386216624323759461067773664432602,30506011840789780536712606355067355,111946928604,86177124829,115170382302,461828554846790351815905760,24177890131257704209623073411109346,30830520495764186554687255288386020,4288379048182891887777912721893,3733781910583041524623105069542,101210690023,479958604479581744309408233,400169500385016218778800618,70457359891139638563532955323616924141,76740511726170566685478748403331434632718422845995726985466361,110873776634,5709671416650001142816093063617878126127649275,7700185556590212244138413318780111071313613931154448650751]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 974393671731992966534252269445529156786186598228209211032290800382523845754266282283734769749291130491196461295468333210494414661111541452460302649951519978299566797858081346370285852196021882163395132192866020315862712522884782348230105029333995031132784450430524685805569874117384525417265147909956683323507496327098012248509068132778294701397744148199761807331370165017962970722785345505578126579057458144273635827892022183613079813280710918535614711878452673687946726707054479144251222454750213496632997805048662934298667207114294118658815512854236773262494268697430412128681651130830216172242709927438144367377039882231701971094011031559595058730858352444258129693382061601097482946886279522900574000144838722061118298445348131787723017173359167978441462195826690789643967926986800400495209235720229578614627188271353223512979278537374867886912349327620878742780269061557179849511735017501820130333991724751281687875177998333805012020549202828755792854015676483183384994561469715547165129011729217074311790477209979106944359756447322253607057715456485514117076769307592765412005692889813106876584408990878142752078922737094734383800390122569289889508652986219713539561407742884436755428450078100417862601195283344994904128091341025181616002927076878972344666586394209417424496168081796429248865533610677755258360686357003162641005092740165106239555172096782212928463797081596543861058208711360282901838753015319497327658055625617933315767639570400171988588093516545303670032859290054109113768650616417642151247410302474438289729281625650226358297488918897068114057677466760674596501525565676358190575312595923818718565338756781079962497829883005390313976870724247414689746807817171534955003320572112679386300545750227126260274223547105667877870282442466709368415555999066713389334984652630993843660402018325924764486543447355374890356333339977879989156004583817015511028138460790240286907753254853576166416662635782092509166310462371753041489728152144799155853402940788721427927656724876166981255069924615901961965307678747110321246241729476007632624433801580917339530680768551451457282650464162245774360133190757189015965508913443575661328665331908660835532526465257671765016598097743540874364921156636295392630984226194628825552632362955080433495488199264984632497467207162853893144846648079264037763878857525633162442506762461534112276273884553145495792673117939240717319905738056596104525357038681615724182556910571487187150114668818546372601802210477360275985522756514882090128997930033882286932274835976847767520115667048050209376236972831640411148165898227501179561193961463088336754463949175670397444393458374359674266522454312911288159639833637455991583471963026788881647843877229403458183488529797791574861932976332078891315929161488341107157739757494985352862966816582604063123550926453143402558143903712595183695084699055078398135049212547946068359610898446256235363256315123332138359206474211548870966428725310662167974817056151206209553699047889332283772107570050800585602776905549455385760466666052752414196961816617639275693911935682778866295384530751440875630108456849066344290301988411003444664757678208416515283040476919623934949000682678988748294853782526821396012813841800447471337424166947109694088161265291860481747896503599018989422260276941842115036213279742715419293953072286602159459664526879242237725681735396000436596199481139268703199960744300633522334923515473428103148638465654546885406646783102359145257040514232283842456947277850929214875261299309814723463754483436579477522335617891125303301727429089673917554426590304824912168348032672746758769388581192571585316479869649775462779908933501271729976300561940121994935969155707892889077304315739880488305066551820403812730554030483221060145125875326142750041254072444545389575562595409271075968830407008037001606292239411453260248567124734976209945325211747638212272321967567209894823208293374226844904080981953608165447580773162208945725022324552930813052790044483501031541454726837092128438700003883707541687109074144576489097755130714191534409632952984222185372266745915452967169738502399798614353881540501741750883758052786360764692318508418212693651372986396980039491421112668242041585401977684490012044524539751983748010117663688588517714615589912978323186973870950078194544277907834882)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30506011840789780536677421982454280,696982703574227489305465605738508566008329,3733752895034952956850416652810,22717170333583424789525594194350603,25151445798269497118827035401425425,2416735828444972180940004954642,114097164819,115168154132,696978715322273227601225813210044405649948,227305210955793596409877024,27585315141253940271372237661835810,3723878398533908723922275439140,3723878398533908688737902826023,268405146651490075718423082,116242879019,3763492480676610742045980365357,3783299521305122776637540635187,102282859060,3783299521305122741453168022069,102283252278,3773352469772257303688145932855,460609887939227939716796984,25475914764209097614608468057952827,24015403004544226548948421135438396,85080734083956028483959120700346536511,253892933046530587658666959617190629961,102821302858,696979375635865440794415236090395400507980,3763492480381408725488492253774,30507002302834934255441878655406671,25962752021863695313052498299490896,213351479155282403686396023352931914328,3763492480381300654490599133786,3763492480381300654491941311067,111947453020,162184964378319173067663356096038965853,113021063774,374776154674522877107835514,3070166259093691429063660081787,67798417171261757632956485501488140967,2476177510334501825987165655759,113020539603,110873252564,86177190613,3179184781248251330974113829592,302259497341767517918794457,461828554846790343225610970,2416716485041508486718147039963,37339633152170875228893,696967412583903376551116235834102146798303,3723878399419406482655862362848,3793181271361012626553895588577,388074338762350189234426594,3080149569840360739476367479523,25962752021863695313052503131984612,388084079850297972158829285,3070273863969513885511768937190,34831632655246777520872,111949288169,276877368242553078756578029,3070233959382329738058779628270,3723874771756071478709736739569,3624823851101936661010415194866,696981374102783355927101626065837685216005,83086648750900355681845256572353123079,374784271350003903954096905,489630011036498777707057935,3723878399124258614864468775700,3783299521305122770042350179093,70456386216624325530816945786311742233,32470161148251430589211,2047375332365407684828060050160025454383902,454574999821002989960434465,379620269776376397172642594,33649959941898096775972,26043881735241000870702729293337387,84415795418924466409405199440967668525,3793203040733890052314860622638,696981374102783361978372380764608531010352,23909826915584906826557,302267467254038449236808511,295011108088938300936131392,127895220419994674564521869248765150071068923040577,33649779844097590301507,35420667275173707649861,26861378024972473799495,23909718829193849738057,383168100815253521239532163320635263188547134939370314,220050178208687569570337611,33059484033738884518733,3773371812585659403318149387091,23909772878986988360532,32321614270791040504662,3763491271455481050852513190744,3763492480381300700669818606426,24339961183164980600127593654915931,3763492480676610709047746138972,459410703171527897864082270,295012731564574974148907874,25962752021863695313052498836493155,25962752021863695295038104085500772,85080896402675740690495679971961869158,680637185043761743939122031412482794525543,30506011840789780536690616122512232,33060384698677232178026,3773396000105323967916474635115,270826834600862953365214062,696981374021653709050014098948264025002863,25962752094399687247816819125556081,374785156793719442012574579,6302367043769518815121496156364986520333660699142631887732,468280382616925646485327670351186534470518,6302382013201020692849479655306277952221677405862158570360,6302382012835422254254795015647934427400760355941180674937,769331915280779119681207920368236982094859301792158586,769324971676152614789325325523924173755724076717871995,6302343099623354405734871900260222351933326689201329967996,6302367044866180435248283749432521575514320732000114086781,6302310169067748267740120285433667872254698846721690997630,6302343099622685209145704136072881033963473487399004050305,6302367043769518983920823955089345678324571187673729766275,85080734133499024581226028607584113549,32174472690159508329358,30108185147923100734351,32173968282603196322704,32174472685761461818257,34535655966782998516626,34535439789602838221715,34535655962384952005524,29517817271173190390677,31584104809011551474582,29517817253581004346263,30107896891158669955992,30108185147923906335641,31584104822205691007898,33945288085635041661851,31436639013189729227676,360275537912893099765470109,360275538129070279925765022,442483380261475680100225951,336094069753274360757031840,319167042135229309839872929,423138205676134613663028130,51628990873447925026504118488013886041708082107850048779752356,308303831273901293110203301,272040779628476411782599590,253902021312832249476518823,1238086331854510674207962862504,1257898213499503969488221246377,1257819624170995367112986006442,3763491271455481050856539722667,30506011840789485046408510727558060,3783298311641415378067088446381,35049271596843900279592537636475822,252583825181264243213455123230047507375,493256788495342665231176624,493257378863210619048629169,113023030194,105504936883,475112864947218479671546805,475123491568991181428036535,106578023352,484794898125908214825685946,489630601404366731524510652,109799248829,109799904190,769326433356217685353675176809411032510417826971816895,769326433356217685351890324764289685513110468858647488,769326433356217685354324213916727885963984139012969409,769326433356217685352539361871606538966676780899800002,769326433356217685352701621148435752330068358910088131,769326433356217685354973251024044739417550451054121924,769326433356217685351403527121917449274913813231997893,6302322142054135278429934714382651879117929016624084325318,6302322142054135300213323109305853204265555171285622756296,6302340106832885890538874199678057437316055748984211149769,6302322142054135278428605486386866963245025205165757469642,6302322142054135278415313206429017804515987127962662867915,30255578934535570723788,34682797512225863111629,4863988760683451344,93909598617204603167795657230610909223047083758547,35419928594666541585364,32470161148247404024790,51629015375420936121376404735489992512375704275566673143960538,423138205676125801732084699,1267804147680352996499180032989,4169536812676645655879899419614,295012731564541987458782175,19797969280834683930549271726265312,27452034081501942354914,272040779628483008852366307,6302166481897374617325591887806246577392698230885850190823,769324971676152614792002603591606194251685113887626219,167500983806671164854429396569808573422,295012731618624756815860719,3723878398533530386369204687856,3070237586602510439716138193905,3070237586602564485112032072690,30587141450182345047163192283665395,6302256279480975502662692158609738334058059181473825461237,2060145022143449308805405610998,30506962616218127946426125511300088,2416739461273719756116578145273,2476144861072528324441068770299,6302343101084856064843848654163482869899353762371577222141,37488252071820866032639]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11676696122037248252551239348018924933481434877617004967195239156301462593602065966903020598958829365400343356315536479233395152994516840671780779346956495135431863969405047546395333425742603759345574161919662313004995239354851272755110456703711714406437587769071452659021011515974801554333294498740447278121561475036795505993346033441685571517152512252703603575046542439991788557817122416764305617614164340319391118977772532368908292937339939973174336056606238562644354727144499336116110734754956247420957382904851184544771323072401162102609044996649115095383806033172693160919082260162826767908354714138876424280240669653045770071108311072246198014697838293549663852258708382573552492280345210038948904337166841444087715473042750187438987857058489475888359944249214472921810949423796405367177098465496497097033810893125340036580152470434610408263761206808312534010358995805368708868354671886158716350329109761566982614796068599586502499625517016761251768336423617921037915806307079000556234929716563234750988733453861270060714565287952912633880107480173972835951756328277226473473867224631215620106758826865229660336350306031564963185830476330816549629038357333135699888555535640957742917928249324593183507247493543966720947514615061598363971352938004524360732571246884523798343310870316818472128428293100502529032717699594577605646737047936264247494573067626762872452094934715925349935979713228989605628790794352250950295019369813019100400246242895345906106542065965756499029230089257353201040837061150637051957487660678134069655703901378160599289774998721951991740737727281777382714730450665783344332176195326986718391129685235230065556021244282120073791255864922728927242073759586303650742089646418244593826216191616597444831034826273230457740772921138242051547796661505943364773812652280162122760662863384701702712431589328035491245500516472308018300796819766901765984175789583209925568097299952633849021156828614093461947338355637775780589340790216255222963817041726839536861019224302158601670311288321069499016401001987344419135460200450498142170913135551736574153941643044743409263216053752759566926747539824545203799906356124594443698941467267963471572533703957096783158524625062766395593312871894622935947506569172906764741254101216320679191795017518169127727447752172253094701924569724496706955096805006286855938981560242769048075220320198761539264307612329288487755973618201319716427108643219585931338604525739320016887662734503946389418555065266508682436071971907249982529885962040692620036463271590536965027435277846313316629047921945943084617557373339447739173216653271501026550836535566521972050991269001170074123097715609275903953386371685706506819620756208256264292174063926704373520767325451709590155200638147339821139178960300098407884354424383844399219294791077899612296125713639094924924082652306872384771862762612456317463769161359669065778297399394783971635523183065106784581394534292848866471155494774006676704253398388570535883155272406322502122920379060553700592497682001031265577611405765082585390157003008019267086801028149686766601693463981701987419187581029954427767860043427506723070692901187100498833693657091110109546915525141327888246498637531395872634385137946065333689086561361273749774105519890288830473207971087238461244482188617346822483813151435567599227676652593395490393703992426033515373298958138917821292770443741003475556923466235384399626738416873523785162066378997955327108214000193320298748954460239873246821614273236327347683629828358645384171089787939295381280944498136498922992619336529355163136997151242325270662317326388599888402600601213882924020539578120917422262967497008377121061299251605020766267254955135277643398610669365003576011685508653439306053695769677810372184620)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6302322136938121322425057521164243374726125372190940369920,26043881732822558899625518589285377,220051213280179667255104514,140912934652878762299965747326587147268,2228560484715800079741590737925,85080734133505068915752721102109676552,183777976401605026627982345,37192960029468036305931,249913038346299138246847887147439756302,3070293205454462146271476519951,422941679613421271867091989497855668657454007315856126596776629265,302267467019816075650634771,32174472685761461916692,2416735833167915194939288753173,696978715322273227600782983254887592301591,94230647832,25962752021863695295038099790009369,2525624985795799388758018593820,422941679171954790446361319749306112580496530554653687622319117344,6302166481166623798660140428704404161034556716659837408289,3138925056327649805029766477880289047087209445185550488630,32764300128355721909304,3070273862641348312204681221177,2337456890013122228009368130619,264782796933714012697236541,308303831273901288814613566,34978161647371867460671,295012731564508993519981632,696981373615767788967370575634328238167105,696981374102476294813105850433238800831556,85080896432356078487782381040131937351,1219719562930948037182160720064464384889930,696982703330749378297483459456909171987531,696981374102783355927101626065837685740620,2228558066273847025726294824016,3763492480676610673863373526098,83086161804701564202666733377900811355,229723652998950395410486364,2387020430027524740010880537693,2416730997464582686614689027166,3763492480381300674281539540065,3109856503120181183861853426786,769327530196162086687646265364240592340651578066113636,3109858921414632362678089487462,19148892559436573398894741836928103,2831228796961461296053546732536721234015194157999775204918080143399865074155983983,83086567542033778560863185592665511028,4107742508908418165,5397395639021407137048467986849182812005930104,295011108088942715088802937,37045314008291889779835,156867727846910454503139608633998447740,295012731672674566862410877,4169536812676645622885960160384,5397357526730481009848130093306693315467613313,2337507670653596706381431477379,3464754696045535733772484504031565113708893740586067382543874299696260,2297893588806168727225953850501,29694556988227655855195027222860955,422938465295866269177119341397810435573019112481212250749716567202,51627470443291805542214034550209175530217280804532816926643365,36455018197933184128167,3464741532411228570852538824181032456556215242574702416394778705826985,27451889966313866499243,34831632655242214118573,25962752021863695313052503131854000,25962752096817538851017280992875697,6302274246452469263408868944860138888254274875699697194162,297428959638095568348845241,696982703574217583366856150860193460917434,2357267556533577324573147829456,691536856150918650112532729344155108447442,6302343101084365252440853187325987197328825415622913332438,23041728512206245164304390127391960,628608254103506612568437919512816461300472569293975172124856489181,473909547045901844202263774,696978715322273238481558189741706977776864,3109856503562993133419739550945,193451598171349688572155106,3783299521305176813237878625507,28042438110221288936681,3549179592655148267,1361287663909043520254777381361671472125165,696978715159984189434856885181354175927536,227305653569584767202825458,51628696580423262083534013786003379484207598755299238821663988,25680714168521618855158,3464764571283007974095592360777347942652854240482249153384258844136698,290167581445112009000785147,33208084954392925541629,2476146074573644942872926819582,3763492480381156550297638573311,67797605706495997293460516603259196673,32209664903508998459491773013234946,51628696595393059406552812359665703050291859303845996933321987,2416720116099134423836301366532,276876482852898333780481285,461828554846816746537981191,35421856282648058959114,297427631472515661773640971,20690514167402745472228194331530508,301058541308287839143499022,28883300220580402643788181124977935,25962752021863400093087530717975824,3723878398533602380191299310865,3892234614885201898028365321491,25962752060549764298607203038565652,3773395991840137655824617051413,37634727000958949561623,3763488853161210035830299432217,28383337892913380896575027675722113829639370770790264331965913630921102620,6302310171990929948363514366826169823433446072925603927325,6302367047789362115871677830825023526693067958204027016479,6302382013201020692817576966462863752171760599580353140000,74445774203715787254945616538280203553,3783433726238289540885537297699,5709671416650001251754816520731342320740635941,30830530401702795144782082156172584,374785156793719442013099306,83086648750881012868731422505558349100,3070240004454149668973682398509,67798741600669224645452894423341995311,3763492480676610709049088316720,3763492480381408725489834431793,769332644113662919327281784307083433642134755492140339,422935652761984930567770015285663312768572229104676701744273462580,1383073708244919693518825412260563230987575,3723877189608053051911195858233,85080895838114635599865756829499790651,33059303711606328694077,2386991415807583766335438624063,25962752096817538851017283140064576,2337456890013122232409830593858,3466348180898894686956422927684,19797493857452180447155474391045448,51629113278514901975239332631262601360201956726225192920978825,1842265156787323367406785074571,3763491271455481086042254513550,3109856504005751019983640270226,3087211764266984718139514417218492023512764583397746282919247805191633,66506041487510356392994682447276639529072214709759]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2887747889661168645406256686170389470680033369266770100819683146085719218510563512936217152767825684000138486334886601269852971254464179614970633283149948175969876837317139620582063520304876877909978930516481993615397207088802658975665295770796950693912027886695781680486418776272558110621158981438027570194738038642129927401192141791295030905090629358940015868390426043281212013551228125344450230069036651956455810591042037457130852112976766444075732893142700838690287352157372968909805544221260331044668256220567191044829831492916363440314641449290481567841632738030310019509229650862949960575903074646462153623102603993571802486617030885169826051076549844407391443021079398918109147217607725796609623941788274010289026358967442890502212632979077491217044601240706148544004059798121287028247091285750878730049734392184248088956912811629835353183492372287195757649367279743516489377972648737460967897407778797387923994557344986248504792962898578515973714723884344151225386665619268514685142529250325213490344975977315669888083753969422666161597685950204192439629159919215478319061840370174241570489689056191419995253002079198146833642429473565928060124881787803026909556429612470780436129850636238647108976499031722150822209244951128769648614824421545998021334393194551928553515850682553204991102093543339043338924047157950850185312047055328902647065974842525857353113631542363049772436774718018809352733930781396449989756617619631012966573297970566373880257007080411962306008129207249449691852585234080152818613239110849131026664270069453499557458468623352594797579017066381886666713360257003042926091187445660475719420250412070668683392947202674979923692954948732693099956230747852979948311991212872460969434384008442599507321920145372465891309994476004156362529066003783422457791291428790025227227597809327489519911073444565874916789512502742362128944881160563065236883764170023851457406316930799927752688633594911943475406916146858740745102882112143693062108548758917842659658641142082938231982277897966523281301003589185592148319871869079689915721207416198918703855094007229076617331934786829312610360124717308894132067262852917112822618472571423814035864871619630096613693961957037349516027310720513839051047542686729251750465479594802126630852585270461690141359851217850496659380508530883706919228641625158401243827941754635190331202140922876677673081730396882801141585225764749820904274607950058432668695894121714259856627704880410017872073344337282865883845588318792926814287341041862760702619310618512298857751485175145773886804865035437717025319387877318318126978817066258053063769980821017869459749193701858290153147616312001678535431187808530408293177446794151574505357071240361288631457040762819973740030815946968845219530373919675634203262503634742662492072727289029649891030558825481628005844393009521473493741025495341730641081145056224369087598790938593950256236064850782736315293731206969392747824968898249322291884385360271826318290298126030863365404797546952858647660491260115832418673467155018005065714088432835818527806625718899248788228418612924498098872287740729526434767961000876114753002108491649062360344931705256401222142382918543336523221815411988361991677020291145804947667988079868350153665474538678156113719549997471177540052335840857277727989685465350615862959739228038337878521042423242526560663082115033763477111224933008752466079534846)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3882296034098782459322528667154,2228539924121150308230227039766,3723874771756359709085888976442,696941492232277942986023552320022304396965,696981374102783336583550101968689448752854,769307432184497551888537625059577489027148480903026481,25680299837352141428530,6302166477512557494901433338134999452690492420376056731444,3763492480381156539303864473397,2060145022143431281212756727606,5709671412660369727223117164495756429138106172,295005647150023188899534654,2387032521352242679496432883520,2416735833167915194939288622913,4288379048182855850182652729154,2297896000754165316753297774403,2476167837747515529981718927172,3464762926782958611970785935694497518102963032087373739857589037864773,270830670784978366701147974,2476167837747515523384649160520,19554233678300153756698561294374729,3070244839271966386558696986442,28558890586300848794977315641628491,422941679515311625697785721080871797259165321618145840998629939021,24339961183164980600127596876306254,1742394606937584860637016620606705888040784,2476149696628070683185024571218,2228552017806835285576793921364,25962742176372263129407868882032470,388084079850313365321619288,2476144861367676229619079419737,272040631477986096472168285,2466271569364566459110237280095,212694653870081251430629978591428777824,302267762492004611255801697,35049241881443712377145271124760418,615300976753017211059428764651775691265892,285334093019179959473772389,305893063778893483495561063,310731423838972927658334057,85080490189924980418096507144166086506,13827159004460654736820486876101890863656540012,16950254236503935526301952709224730419492755309,3070166259093691409269766526830,3464731657976636688771120345561158785372436937992191026290755785103216,295005647204103770776639345,295010370201167567222085490,51628230561080074443192181878348150187827884698215304758466420,478751154849914555341412213,74445774203715786664649797383481399158,960849642111876933478133627627552865785847847724455827,36749301299813494134677,257528356446190115056555926,85080896432399606901774991719746803610,357850307612056555664676764,85080734133502650030519299188020516765,272040779520321841877620639,3723878398533872664338930374561,25962752021863400147132925269546914,3070196483124643542324197758884,3179184781248305345582339823526,34388009943404070901671,149555675508627120747522684244203804586,25962752021863695313052502594983851,3169263123504034417097611057069,256314707251099346485909422,33060384707474399074224,30831481242412103922122629107849137,252571494337839955330118649648293779378,3464762926381027932495881309681457916827919154020157966859067752093619,3763492480380742148762907875252,276871759855834540557342654,3723878398533872664346716018656,9456506967460928067734758309541439606161840105,253907698650631610280138872415893886956,25962752021863400093087526422353902,13382069657230765027853973417681252509699938288,362693684952237913229596658,2386996253282290156061313079284,3882326258719940343936451811318,37192960029470452226040,30698553024673011177467,2505892904176652344478271346684,26861720371111921391613,3927605124642084862,51652612997558112589823]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 93751172108447961638499646227741220488452926259082282342581331181340263091141540306193578954317485047561521872678607054519369655590598720594994150723469672589244147946763149095499587379491091015194474124161694111316800209280035419457665003075080618177263804956268121344806615786337420771778222364897525924058371613657402609020871242073703320523715434483755983128461596482919933832219137644279445890184578876035169526875783939307185890032950879166933084444526285941617133060250032028754086489623373797060375102523233120689237643093066993932792019253588872470974664792417825482807203498965635197130844830833345660953003742653406781423904254707013324339379920332765501579600676931468563417927043579715751507429469958104848433992799155731321654731540211968209660899021429327460602442478660202668922329505634748938150859650371753111235659805954067192279556983314270506178910760673244749954340028754528251669891985020174932593969614239321044489178204129462501393346651209562406649000595304340746775773468307244031583495261763972989293544764703068484798207778851788968437278004163066393455387555484047132202624681085969333468160970284813923492515492591524350325037421968846278773474911967807963773553011138811008600416796279725599014480109578183546368412788815896665392120695552868367272089465168729940626070522869325438266264186438334013211856887552119901362674275017774771113311565650207750337320708987762642585881980932431426975749892502714283265999243019492635452465094008154789681307508657062301830033792998027866799508601822629803898374975622033321639366121556575815658425929503908661873066857194262210273318773859026459020188879115907554079147607304239667804009938331171868705693132147759855825988083395899705283542820843335062974431751242275693223031758482154247013523275442819072905180730114480039538332285183050400341698899319126756986011628947318473442342915106826497924527008759823078636715383796529209256218577395813086340980314184927182487465290318589192576568120200523141646009160313096088994817903768203455108022076150873047561140688630682433213041505993107215711296986530348655161238493321621396920896647171081821228600337599680066040533084668696421360873795739276404422355004668372463429422999392952893396932775602512257167703759334945965332808074280889730030796295239975893730377608279439277513063125789364677245228069176246321444537165430370214610441133189322977995830085660323092751427719922191429548531243887204017483068549692386069444773936468076900243985115161825627181944036476189117714521504456873644669177737096052596977895416797554816346075732851199116228694942737418839714260705105508153200579650678265850985141214680688644478762302097461027801227080533190232436760465338781141915156056893583121949310684486181547022394396411426974705505391057678371956937637735531230860254839606321688621083315285677890446350580742556053121504457770457926990443471090065893274682327758447692559243638601320138063535620605815194309316509534620417667148809894407553082055511270238435521374099404031263100378483742373656469444153976519242198005500901180196227529078307549876308853494315069135118287803222671248669)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6302166484455002520777595527771974730267899158434824493058,31436639006588096059397,37340461887071689807878,6302343100354105077398344175831823550987587315854639798281,6302166477512156054265270433243374732691616155327492167690,442483380261466868974721035,459410703171512495842433036,308303831273890294772242445,379621155166037737070303246,264782501767774642820323343,291385954105702490733385746,272040041236183747312162835,459410555597559907776632852,291384329711228145885452311,301055737187024657055356952,264782796915679820830971929,454574999820965605759784986,305891440501511969968035867,2951402603913293970901254084636,10385831803403870950976639739402269,10142403264408715382376749642061854,3525793483957514632296224036895,2525696320241621097392370751520,422943687452197246053221812067229298540054758311584592152727820322,422944692965566191376032966622141782812584186996342790406146005027,1267792054142494204109090363431,8600633083084024112648552952436776,10142403270453049909069244167624745,10142234890053606314054211425572906,3464762924773991808520448874179160469857750717004307595437753842440235,9087618921352024811390322480584748,10304702164991035931339861804750893,249923746626636680276808656936198346798,85080734143368688331677951454622816303,85080409565416877166995646704291878960,166172810535768285987940306368754325553,84416120135610193864954839932163856434,80427868191265308566993721445680715827,57163132643667681455728475384666265652,696981371668389068341547059906725385377852,696981374102783355927101626057038639700029,15612209523925131172426983630989572082039035966,383169562539996314090547665755661853008760671649863743,128617809089700860333219428829049656055407378110532,305890702577699229794441285,422931233216403745205579145994864673962723390438653624480491640924,28382542480682091636992036266283608577709105396790084034339292646713759840,8118456822332903153371197981636610525114177649,37339633152170874706036,5709671416650406791040807536877809832194742566,226095842306254599969642802,28383270479881270024639733252560789258494891463163425236501369845351094640,2268132247813176961412035647872,6302292200999860860642084664478019207111848447784763955615,2228535090779325331316591237603,51627593042942017793533782416001277241906284740630247059134959,1279587991455373225444347238483499844803061,948683696300771863801593395029502774642565208244426336667494244205233777183889919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 240819642660789907896656213369867213328951486873048424696475961742203641952593410059592462505570796530346649757939913158756879826455826403493324514905541735627984699677434963199844132311433646078190971000579312680834648406074408702527904902207675651418336684718440997970123457097573998779184165285198605529801121037672045325342262544055269625464550388751610436949319252167980970516530112749357529199746797660476459023929608317642883680258566149582996882555866366018780652858693331699822531196809063953615758932935200334358145611348777422156863156296813310927531981487283048770447654919367015977066792846062069217405413623884305538095757433783194851315011187444023555412196433855544861934027132992913538800959230940104407727769975889486723472818864768591902907800725758210736681782001780520705372069917009833577288222804865215547770055330455112447636690622648985498927596626885741095971412518402218647296752509668058359538400148398933713413161074237665197906622105090557259330520529536187992929507255757928603334441322735824245242315903749170651293262629711622305422796978305532818393949609366988239942576075896312432076492433713669255864051350871450986650153069569781116034208531339522111331394057120787545280085885931809983457464452600397985252812300810233553882002694078262092656443871805918607269849586194698343465351471144359200601269556460283344630505704816113680117194890255454861903424213954597806218647522985954292768232784976497613070555271896473045381070637800431631270277795935598754543137920558596781159524983373462852382075656391023720581849321876172407297854586415196179041302357374531203872362664367927715055068005538965136636206145114683863530687256635881481912181619269610759908093150137152262570675098545532551039357559587453922144280431967060638054764103186170482857019232591254728475057738655157831322606933339899384626254477889712764941816564186163852329405823585394596579200736877757069094766542956344286682670070588014683170368931333707935498269455873105780204063587475200166378698619250310338959827559729534476935906851484571671547982313458049928600163445847542598260208805153949724957589909148963143148766464391680911901613619423077295682920003460550185607131711236456784613946649385676929949779866906157118445735295430414204661988931305407337788721297395181166927631806624625165516606163503301685566177614356091269519579078038612048201527463070109708522314799469618277836088822402652544382680252263431030157599930073232169069005887980201456814373288967937182118325663206387576343570308256166071313693693078751454068764606417072805731455634025626027131763965128860156544714690290165377551308356689063117058780950467191103066507834777879770212999921049576577040225701104644617083619312084074919452748445665946461750059466725630982793117496641013019132818447443326518084942289314386848689050536293014475445939142491855573641718168452900177512550411780208889435135638170968976703363394739286513196526331747577245680669529791893736509685744733469666429306801333924342047240214769346981421458103743836433922436403056598)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2228535088418015971499210840645,28383337892912577255778691360212545080678469420218695807511773268549737032,2387032521352242677289356565084,51628647429806052566938827307605119978106456017375213116103337,3464771153100296359790152248513661650350559062111657866719879259658923,1904777179919931544186770261563122905957195009059745338579422855608580655870286545,544818953545673681566793995182450823895262137294953173,3464762923970351006197457282693700430264556149421708822031777791908567,232515309911077281871302302312357550515255972065155081907298404477216274422506,2387033736476961006795447835371,28383230039958256167259384997948761316278120895888765565002655424939203310,18256347677705395673207877080128241,249913362567718171992340805548128902086,127826279191169361812736071993591837676400422059055567107123998776393232527011334371318737,4715957316268826249397370620846485096898617359681979289700494051211722838868801716302710670528402350140201975,1226423481361100451074665164368597387550748985749318707366858207044356253657399854082682690559]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 491501019050757204080069669387829489463560639029904140297400491591947972253020230513167434433008727885069149790394706331952113590014527116331595709004917928381399936502659487523609772494614955951330483253656931343806660365969828605541552288228895759026906314286635448878427761624044918534463303955008100811635361848887109483759451471688271305340169948749424751927539391550601233458154186762399939957161135663898899837441415292914187789208003626789517245889234634747803331961615646111585903089868514107813757196767056742206495224104276329155220151243215009973336048242654680303477446433750830606253073440076256368930132965486331395265988726638996752696702798594589769968267948340091447638496762640406376176988801459725201287401588499485993673628204043288563318641332699437630680633201027775449810473966187809792550469375498217417295636104655617145323036208824617335912596523477356556569320149596597527779267704964964944519305361099333008838895060274569348836870617611439166121578069184540145890236161144275705877755624651089162766887804902273963758541320285564543500051972223162036750417012639169440236640396075935390941253864503032808754282366604557685508547169425097495161434045040514056829522647566115989549998944335764727744705029061500000694252753639259972713439610540043572976992060400496322493475733203339616863625550455202608888394540989256958540725326892025364314818652856711640467187018044703806628430698805974117937284719063760761541465561048279390076691068319971188154097321149602422750372119257156713738205145313750084840525918810507073827785138066556822578479492086561764595084618520076494379497621946988504568282859064158629005182287082909994008567402054261375006445795242467191118612558093961695303249794681061701749663109288010842044292611420606619792279719813860405394156658767286639579581247886045842395589277508982800858315777354820212792259923022253948596280177353358777646184426130865509958986136959157795819747156803749632358716921901802491690102952161874039891263394760468881590466477148075694993895585662076452354763597428443468462168490772329054252842285648550474176754236646967641066223812250421694678493438521490323461205443015127814252081928713412263529489986360765822477941901006145541219752341012994033345477144232873626137334813857226883218149084727774158105525901962124649046619412928652044918416696737011369117066608356032292587889432569436442124020751074515896894026108394327326362262792324901559535788754727875075367747336639212480683142990105443257792238421850913429718791818556484167075402568791589734250035084229278647643853183537564779943164497876160953131228932582840496781234425336362384077547254484435802705906385760695326138991188465129298977194038337940027468650899989313093397572409101666208608321100162666721010333788595384834394675252596269693795605166758284875460975747157545916060095219619458230922266426737744)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302196416374758031437229298828280913318638274001910012985,769311085983246815385566671682141343193603910776298557,422932237871503346800249500427864656477934969723243797459707534399,15603764203806317933966437453082003509085414629662283041453446082414624852326113778754,85080896392752877563080789304779512904,232511775637284187382641227440773245664661171865269910195407219917136853900362,5709682305018045371774806403559969778489826381,499303630770310708948835421,2060180080992452322434877004940,2228539926335264039821157899405,696982703574187846202461666431055875579120,691534862065506381993547226121776928300274,3464723423423496204965283547240841319254880088362182080574401052155189,15416364608281867225941056737025337,15603467741678118061424933462614810847018139884076149819513898507349279868173809524028,422941679515245768241264441971435763428805747759439950417010531646,1904720183199889194747555719802565741350150315574305402110970369611475108123024712,2228560484568226127152182828361,1904751847528839561883134473468125511478529695179316673317083507670861090923650433,718423790777537289436037446810386512863284768003104136,1743228743095197694121862143370,1904751847087100822577633792004688603413570035894070116805103512384939129612180884,1842262738935684133750389153174,127823607732416448785383234423862546663018688865731218468302221022796456197151233342872984,3109858921414614328486222699929,87698395053610183146845167341527729344747995471260,691534197289249177647105884107060301569437,27451853933118800960927,67967944543681405506110248708715236977458493070754,5885339670326715054169958964359029809622139878545336114598,422937661728788377617835688863039948152725629742879761110794149288,1047155863620046187330407294160551807323995157710431021395072634100971794705334921477237939636,127827250510815798271694457009745461934610660308797593341646173890955871808189788018613689,27451853801176330837435,149553565999368174913347941166700076482,8296868230432049580718073314612068084815797700,149555107502112133697378280161702845897,2080014525801965732132583763304575209905610,28382973844765279719192369064989908440801568769837925782860037821425425869,82219369763317445609812387722598224954527704194520,3109858921414632362678088965593,76738991798911685016038167299531282260972196413661281750097378,51628402224534664864436610001906040561749971104913441766153708,1047148401221539604681071930968029673128879465524840179157865617449226089258165034359632862705,21238985368987872971415103021705332463880697956499709161081563460820642458871505956285753604408044876089975868531605945359871]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 81272817459429640986120696819431589612237716227471767859079503759152201169723062003573231790420594375935387658538641015246719083980715191630119302592659790714605957862155239036699246157118813739044769315488395813588810839622809968529197023969870284625851527766495266627934422539974945252656913651341514892709594657559451158853673293035003348366161743188019280750692448100250359428326723289069527091143579694581639789521874407796735733388601402040357816668155815600178532864958828159047364986294432544937059761422475208118655876181088856328673391013815199931983952470436318345523928619653761362808692613977717972505196833427180500059926098633145398493928448746266320793794809685197407587250082021850340684169559479116256146646126219566861810355984451982593708636668771738492376506856561918086353995065802618816654414134286017547055773141204140429843114589928986603162111226334487604547100055542111974319820156416261566169747590124104695815126808726413063626768377505890740192945856391202463200273368597519258219442326361222261441407202033113710729014702552088273150913096195829843739035585774194273786987645941850964150439286291276861178958507404451699131752175656723564102190149434436037969805369733668481664282853481548754550158174551808308096830417478433835715152739563392486701182110121975381256984351196627508804647108469548168454245470821021007054086240553924769374317959240855209788972699138438813846712995979767174189903713886185768299035194811907440412130375143889263433643969880342873509828098080071360070301224102823278324417115861287078536949252762455636402241845673650348305567716236790471985763555402860305476824921479722396955851287410990475002044940166583493104092869984322399228611259049519104085107280922777423710775127581889943754192162497832475078158677488421163501108021997638307902050690162922365164891027769401264310009472381834200483456913307082574474817539608872758166029363429835490952896021493349546037116908167660354071017982588221342314199192479921104089461179668602507754483201913729041815038960274973738575754137199983204821767304309193009700091174867635604516013831635844548592395775315425252551897441966127436000117970657689488393901033687518898907235765812896196318691467007620149647674138652651194935309108787912197473249220452095485235352987565758194102037035271878486870938765313774370624978584370763622881365500062312472485172471045721270675259664631387881045844600658174201241352591194118695822023612874082945809534940551212124892906039075050394925569432058454284949000137223350679209177941956861734081633768327729989580819413469360298370232543014741566449526885432134059110553906534783646401894805321501844792158849368356497826099133146869609846316441469564446098541221747943481908795798661292942354394453050413058497889349381583104313923298130523431754756697162389861938637904552846153610092033990823265208445844762866153997949600792267196185059714951041384645998611005681)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [127825732630276080546728963217016566248753058343185349771716334481275692624552603830623997,1904765418791572066201819023372190560152600480650953239676189981341987384146697992,168166490389061856323753023863194558220,127826643441594795989175099299983599397350008651839312420038468152906199103157799165534013,1047163323225810608315297918079307758844371839016743042155355305982424370449336526516180131659,28383014284686285271891158120746983564123743605918306068984608576553000796,1350403946864903911887541279135873610489694,1047155863073574211518167112489954036299556722224805612658097649726021125709679445237054742388,575683578688234286968667327412941110295501338215157376090959999078285521219514866216991886471241730301836,284121477454383237738667918,8578341580469513168360617409846854673915717096674401473158084897669665772888206052137545224855453,422944691788468921245928266489008054813172042209950670197242109855,87698395108084604870142214606461058989616421216161,461828554846755163417288610,1682719543095727092101738244140236748982574308980557620815608883026165602137236894785490296794,696982703574088819461061451322750323269596,422944692867474494638015169135098095571972636113992684547225853920,83086567542033780774400414646629867493,8578239702806852434136647547315350777023935744609588712740327900315190197525437042375889743781874,3464723427240170234477950724200246147892752804677269749118621126565887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8415418453090630148003862318588016328441104749888262167522219848007709975606116656224076906789794091792967512947456346111873762232983455057501419603691547056939366232341764574360029106639886849264850181623604681129069865733809680887280492500251929474071542285939002339365011052770527579868518994013626896500248801982731543521202809088035539048546987467145284436977820737264212241637689026710305881498494094400148499932493847940373277847963404613978981448073559801998721084151288629177727422222931799887141977018742442304313161765239047664435018861182482694974189728451241762258577276010200248479822299598123351406329182822959801204703850555054926620369861645531733971256068743035343904771803771136437039824180854873107920998076943915022489526504111463313506533808083096091903173237426249909085395994799211126305536910056711519667673109328092418205086062972560545921805814908546933856470248187352682613869818892025998090594546034126654771073365382748144150043195508806102956128302528840869685663453885744107515008235011116925659228728890675638437269334506730932014523537137834736454952015329947694394710028506044108845338648637151884607198100290461214369536815726253983370747528234521508267678193397089530204158001234809186593750428539989087751508309035337019468874906559635047733841615708158163228039702678350269205739464058039794332590361618777681664572982495703008574724474778789345782231392469727313399456927921217217186651801113854171875467307673715219857227058587099070347978266861278906398318682518554794389255752335829498745237910383247480535534640235574718846542059477867488487036425810569213722106678077676967735213067278275428398033248587981332694650956291066152881427661198780007976230318076737191136709167054583462239531013952145568006714414164685619993226475053485422935901884095276497602601758841189520133942842422630604674853956610434477403643224344144902431110984979765688073434061674869146165846646258224320342129916643728877128676501974569580442983624548628418632454380401381046669893422084555842995070796154017411181236565741782821751789167820226103323014501773350756759971544247609676991384050031287390547527943915519029528792001193831885826634133056146199693009184516572364830152912682519424751302634567198246406045791363079619545527713201424853573639448801593145667433115147042058325018100909091696334280212857195986571021492555194778072025303369015972623150852143524848630409250520834743358811496960002069243159171147628486979334403063334243365190810220041908816907038730528874740574592858104052934311281388910817641901684102963305574531298173926092575702867360671643481658246745655656065586596867633445717837104639879213159396011512453326483171160926454646612331664889607363685103700504400066704005886529907098027919833349212219915705059996497164929007964326522980635085122948290343156)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28383014287977896988300167325875015941386353054973609137815916494212309199,1128483882054815427291976250097356114758292156196823268,6302307179566193806889193640211784380143319579957996200183,137753666422673856860522377429902136530600011211010,1225160094415779826884457197068861739442447,295005056854228226041061648,696982698705854903083654755735878830334339,1904773560422846551832572270214425017445317611761685007614702608254716067900563955,3070244840157428127491186434548,35420847241015636304373,4316031303732320324158857435616023886352878099536690029050,150907894869622587603185731867889738111368883315197,9367552655020392307668947760066488909638863256635395613183]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 29273298381815089980419356188673497329131672386271057764135037171921896195210870818733078170891745693450825756364078099942180671881236111395436837541737205813267271930903690860110660258882869461027643584003022672798124775993031803459210834137753051345638338527053742664505844803508778794815196014260764981403730623417982618761352868318889270331912676793251900429358706424179540089593803754244012965308876099338749659891587119970777376174788485869691197642748308848338482241184741121418172089882956017498343270324487900498144202452028995922109986951644297940679350318180837798905056900064795548042934396442407798686484386251219875581060860419546451578268337250090718350587837284870653426570134705456511951420449246700891972313121567442637677143497849200212391000937428832012186448487355939356366119803261838218437658322920646372685694705593667400298495861465347457259941531421132941042575149410547650333124486952583023257611201540633546718477451491414999062006530728638672082116439630055156172596166401420549086095732135671102140540654240210900444222569068910771326806479632507419457638002713203594435599118258039750408037724878799694970941698614107700425030889295348482223957218584032742639605697940631348420312760798322199939490544144152309483042374432974144199864524387474514681637131507269070136090610535857980234458282847002058014672904124886327985347084362723019323632860075100993454692675167966820451460160520861536231666617114239767631888894067297445844086746642552742313069520535025078918881231362246710135292362402454155709481443464494580870982921988972950091340409717342336011169348647898876299199040077263577186605348399099870324844914925489759357876968487625190454454885735114674821673146148442186502581086782525987728601213200478265955104351971514335062206383291233624977243921970435593496284288969830976273470089779945184227059774907109685436545688578650535393161700891732879875294355642493269018744829373178130013157343300126555099964747419826254235282340206824583253503409755078979381532034427249778293911108752018720523071387971458111511549506403601963467627701107382406960107312611655734317821476528896451122972728481727838391894438588135470190765109476795117494457881835139590541045250331449124681774408929182954556110192109736609753086770942118418857638208675772518607332724294630255465024132172440919125134660744403734420015512298311493941970202978971562176886607492219956580417777015584315106606123278244754764355668906295979062929604487583339540956624955940352802873517401633471400753971762354237832693959474687176855342011910706380512223554629868174907931808223245574017740763519709688525337808258394570592439119573163645428601741733063152490308916372481843483032086861349117220088814677454094826629959916482588713038469644223616210675692540234369089646158395549738538844717935886832239152132981861390702483823357814664537981468)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28383337861639954922088567468738928691870088655787593741342270926248223279,3109858921414632362679431143984,3923664548206860621511219514746612298316375035753045795379,28383014287976290025724007060332237488854534871816528206425286347047313990,139579116047406249979484643546706714410000672137799,232513653047101767890682017001467921347729459301753723142130187147143876977303,478962957901670937805709749820467560016838953662620399,35356928440175168095509360116460720033882840229156278930547445,1047154868427227373737089564723841628415934492779801562234258518216072723344582511204196164439,272038565226472660842095448,1047154868427005043879386437133684431399110237887363943448064945150046226065895624361919652730,127825732689561629352797833036523628873862736938949107653282118102351301399592195907658683,127825732771079260175868434614717602319979024067651176857893075186129440541163039174173693,127826643508306419351748501261832665444904949667653090441725833843673730923287503224873983]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 470698187077940847849576144612368326352273537425952622653006576590824008004856205594051752243059904958337634142667534044160278679006491052548655473725580951615685652527169095946988319106720274906579334866090005409517200958244663500897567503976093121416366025921572986462961001050833415348419019043996093727940110423138933659287082904876866612582238670317213709266021748059777815515163100889525834525282098325386672030179024252548027683143641942720845857792620860482464619599285843870920178772590172686934004449907903345766808768832042820386150348647498815957008623051250731735701034235174067515527579589214158660147317514945087238778625660635661822518695509757211191540322299678793687743221297205503814962063419192757904193777026636678668307626929359990302906391500673011375690827216297438900349682326602841675620430561475610323339046441482027140617427747832749232895619652756473239758772865803367934130795474972964106079327376155726789091727919352982900445586644906351943480663360153782028543164256228369997293159739897511371942952776206195605955621416508302066604652880834834626248812268416311254759968447638073883943860194758479180704017714292050934811794487618999091264580656510813652819628412272785656085943545929774952964084833670889466268597211601801282367368876830120797373257835182922624424986112258558689631424779664109498059529934438135913462962435251405788873998271134716690767436652051445474656038781146194253552962468555127485353786304074022437208423324804089628382307203864368260881891960887724186978721385696061296800920957088482740321883687574064781079635080070910787987703240367747342782470743467463581409837583800306188412591060373226471787101921853939276797393550491529813975144807901221456926710081073676730989029287485207501054660791791275698248840413731534716464086989104366291375532257780697957859046026457662494999731653905385777659276421449215862517413164054966175463244916794326907501601420463594150246366185349592812380186406029330186224748533930905466791573744292255535156290096846891902414768518263713875894728847357261981557134499176457098703366165141033243368366400087529833908786741461859493718773831286488811461453116941690150031458763494959629652176268615779388291443692288038373585494687589582927562821049472952445839983295815485103325887626865143432157201810296229681733788217169044297255462061105450895917697841544354180920316878619247246863301770857651685510052669272258102035194483749982727530497587899556673300241344039891024480334601014479035755861064827895081300528757708812998772472058539155411425880174328916897400483251921469101164516610646906335497345048832115086281366602889873733261227530850922281327502683376967839256294177513467235632869566550531018537786239124537262511419998878614234854865079613421438777001519919605743482451085133790602153259654316354762711747281768922428040931674824384198977714230135836)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10304702164991035156725125017773111,28383378301559955648048259469261559221316099111504227552200992581663597735,3464723423825230716030031116148109913823110800654388803895732426515660,10385851542738602978499239236576487,422942081642171480460822332823022220449614989725086087836527928554,422931233339009375151690483830960370515692228238701086496531588331,374785747035486605189784813,461828554846755158048351471,3464754696045560262685719673745015232241380521830638137359463577724146,10304702121462621938729182189888755,51628107961443748464613930167129584732541058811270863428429045,3763488852275622205095306241280,3763488851832612035582506214658,3763492480381246611295070233859,379621450331966117467989252,422944692965572178782865701998671933758422617428803565847791445253,295005647258153567937766662,270826097595949486737204488,25680461966938727556362,35420883269812655269132,290175847388020042164217102,291385954105731089848116497,2832519253416520878227651765523,85080734143406172115689785660422923542,3464669120166141966132190400518542939378633118827117614146641967621400,276871759909884336914474273,2416716485631804297076852041010,85080409535702689889409533987412518226,696941492394576843567900640826228040213844,3763488853161210035821708486036,4278471909355921905637562000790,769311085983246815385566671682141343067470132639278523,212796772756637965832398268,85075865770817532749033080858889463230,6302331125539948963022343697982155413688997858925396010431,2466271563903627561574280111553,220051213172135061398169027,253902021709162212166837700,3070244840157428127488770418117,291385953727318742602655175,1350402613336522240233946066489203585820105,275668145617477685215929802,224881454268557395223291339,3723878398533872686337485448653,3070237586159788581946303751630,691528879971449522330355999681588249732560,3464754697251131594799539280852762910805126206454415991277783633274323,45749042318667342390743,127823729119578531324275985186508526923029625579767684789211390615237894249277583377245688,3783299521305122741461758977530,270822702007711306288637435,3723878398533530359980925167100,9087618921352024018686418514683391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 62874566040744795290133815719062670714546783834171396303423470785108481610198964061604756971277299257027032128815810743676393980322834725360634027176999977940044973936605325522030522155281246191853966286319322861080102996335385139969188651370915080665068732084816966248874373729207677502687374321364777384954813412470631233162348177186776166142789875370473593869826939454921849908916595996027399746534041133107933704498628469446117002195396344597797492414462637912197809142934073287988639039717462887842854852903625685971895327539907028180628806985111565763604978048728163367781903289926362484728708483544202589396114970448996684849759462399171535500216497977327592518728725283075731331484335370637863185079663578280534791456617662488433856020312279700380361325031366302187769694946161108530778263610979628154379653400096329203192234336452290985606648074951612268034649230978418269752924435487599443259653577446075332484936892721533175302375472082426892699181980670734957080408593023208402028942266212984373303163952269847817468928195485398576690096012030706414126554583232492934481838116943106064630033931664117713889408365381938527389369907775575903426865207373028770554046266512367952724902405307160359950912256170963411659314795457241253057513762108387316435330234186604054319924332003598806497615884297150125194140922299142111672392622550245365667040685637804545556323572379295653618975134807973209400168441172255390366342906560846141391144284221266077945145639915792364413582344620546850225464437043949000535869724665361283293646793913225118344826048318836287175800385478676527692509677113403388846360358745508140213955735172890967714408849382581022937075812478349102752713379972512156230465529512602016657008721474000800039572540554527865912327541872567158814104956246009894128131235008105238038459471905737668580914688044022510444081504882332539612631979422751072484902335731047235298351016647690426657303869384743033296692285251469496136981134743083380027535506644127192442618625781637292703695992881632055771844174260398493812620001431311427001209277390126348446771426123626879242232691477467425972511964962174412851489259093622698666315517034934600775153338315210117943495588252830234404151942114317218967134083083365046528011867027417075652176811346417837973365614561424134638526695776299707525421174270662171575251488403419546977405138312332373512357472563831477936839478273536080258814749901026377048301327017791892354093833762434441104796518325652214200789569896697101837865591532616304849619871484360509103313698985932795977397262399687354955681534275349100538833615911623772793200233264971871849020966839320456749867075204838548473704102300240141787410651221525743655974571617355434437167297712761400305823230923530675482002094615757058973119770326744309744935623901472190971601853031066744867698914245509031614747559327482674502648439228049633229638718041654888779553956874793596555732622852192857583534069998203936798093342680312121295689865824289628549471960027882989138670719259572619714832387873)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28559782038533991316110324117022209,1904721992009558250371753948725883024497177073504996246873831544920162508136916485,5298052453337308500653793540885476130265791589499226919166402573248006,5459812133340212339421795631407593917634266395460484007367110502032906,646734918620276916583715031846371598338924955991767571529055774220,1904721992009558250371753948725884486177220368654615427260781753191983176677991949,232510008790229278609833245694076803971409076532785753159299330047794261141006,232510008790229278609833245694077963789851089737506331717267804437085839861263,1904721992009558250371753948725884486712503594280994065174480772389118422496257552,1904721992009558250371753948725885582838731592458182678315560243368180272758728209,164844069010805937528557847453176014354,1350402613336522240233946066489203585361429,295009779797226828402894362,1904721992009558250371753948725886313054310589756349642282965002048662769303234076,56375556011562765329949,290168910709783553533027871,295005647258153567938291232,24015492194255642137883793501070883,227304768017763045266859556,25962752096824622490822376517248552,15603912427628332034687416827717683546012582826351087598570501004948407814854527591984,33059159596418252842546,2047364697973504235706489508288067883640373,3070215825937757376390993782332,26861594019615182005822,28383014287976290025718014903485354525664018824068660979469872395979335233,22433835009961551111748,26861305789239030294085,1802652284751320821610669876806,31436620943808122168905,422933242207781008668636479933859774882437111180677954257720092238,257528946742000473761556047,1904721992009558250371753948725884486712519930493711318704916242197539978358236753,8296824640390605603553458465830152253849511511,3464669120166141966131824935884422765503801807926759548783240300144237,2337507670653596743769121793646,31436566948994058135154,696981374102753636903678039636835883296372,1792741509553738363145053382265,7847227311589988588559866300362485195891549600132297795197,28383418678948774498717889279519952691687356583846554456529986625853105790,422944692965566186990100708915466894023781772725918494259510421120,2129476915979868876314823566979,696981374102753636903678039636835883820676,3179184781838457049551477843592,2816296125119176491717607612393825006577369878527928486160363454544306161677411984,229721881895335532666103442,3763492480381246578311063053974,355559865068904988055402359357320136914038171548641583443278572202725947123355,17282643431280419404746526927562397,1263090129056500952017760602799000968207190946178624520293069117889475729989146100908392490656,28383337892913380822970330863409179015392887310885540956401859515250550434,15603482558542301187045408347962433733757291404997028333028300289370387314760617240229,2466234086612545340366073210534,18499667235662476670417514005669543,3525793483219698919139366250156,422942081593164551516868810515701702828397731079484233857228514993,250577651749951353808388479809418602164,769311085983246815385566671682148426779357012263085749,15603482558542301187047054254352402601902863161725273127140822789575656370663741138634,10385851615274890025139938101012171,526859289203391141149380447996189729151819044812236529,422942885160155637185912686588240853462342016109563648277966923567,28382569432401034986554903761047903756729115987914160426116855761961133888,4107749086650345288,6302166478608995933337042415756268612052048478468081362761,252571818975337407740063770334005733195,224882635977086221438166861,3723878399124258614872790280014,422931233339009375151155189718292660417802478596676382089255233359,28382434631020789022195538573363576662507832955426373217427549813327439696,84416120135548530826572844014368663377,422943086027521928001207911176943625792644095207954651922501117778,249913362488490010363574226686024394579,1742361373803810988823193409424846289282901,3783299521305122723869572933463,1137476501584536736709731550285387836867555589324973915,139218781199998666204364634943507388860629688002402,256317953139404413196347243,287123632921345231827787419304745281389,257528356446190115055904628,232510008790229278609857771610504472225636579348197617338569409334496640018301,1904761796423738032837091039833985936607453664699285334904305793000789536702113665,81850871814052290831624681433315358944043824064387,28383162567683963715052440873729103519994221680399057782348064730494445446,3464749760737459634185895208454104906809680776651966945929280650913671,1904721992009558250371954865033252636472414866660660262566636140930116059692705675,28382569432401034986554903761047909207228512703961697268087614657220487063,473914123135642561435084696,3761335493309722032357773680925357185195126296840427941057583056332697,16530282385046878005148,113637461973894351891162395559624940542540152481704,15603808667965713559459379671016066177140869909198062344972247394232715628211138897880,3464721778320673394817045445597498947693858128090995552971332994901992,3464669120969635583030551155002360685549179375448493696380608489367539,3464669120166142020019217270546264432328768106860045776547780636878844,127826400363416804813971179937665824518526971267977372195810666753468413980249233166346239]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 65645288152451781998544505361333540660817068294390998987718414171137531357188537612204044423940201733668391622272021810135280561616682682968200576882644435115925048790595998552064224551915268047305265058122232369769957285925018836356221106289137374382858963075652744693196626872162627031210566206845228587309088145977822931552676626453129866796490159201844746253990204307515860668979894656842262532711119837346315344426441350693317303740041536460369089030778141427790575105645176524591336506035169658081305616639593397521059958019246201015994265369776034729440427064559591271630815505988284443939043403270842688794284295368163713396764165620914488736749870816633236794916626846930967539661556705028436490291369519647943656835177167442420777904886058317342551720732481802588142347430072921226872640482448272116072415574492139895189781361527889748675609474541944196579945995108868641504611039596824422111329840499110209093261856570888606340097184781510494574567007992866224352055847254917688454433524651282964091171526372071967096230816597613092656828103334093452601860321351618566486709516910887862861466440653533590315640358280853352664545170084998370027343977083551383066416041268683278677609138913150583299346956540915533461518899032542488075301078513026342902581379601885030855483030593729378771448526001931358078831451564433324561866293030965428635027295879737068493205147463040764754769269862532423883887992988004497582206923685721508819475103519134860198586743410031400741931794647907765184608834114959855487771791872768195280393701851665879882107033757681832578285351585741031414102777247473493041702213418289977811234495612864080704572446815235520455059266760271897836815408360915127227340690326902564677231328187349343151046750687156008092356998539545608703938561239828735501640787874858042413176005057693365614355707413944286414943471792553157502971953922998823073246086056376202985000967609324174348093793650651837887453456128375162011334089530477927140646085046786103389092906714869474151645016461923076272724091956307883356966341984914469504075576681612210989492993556301558565183306001813775056833442289612836763301529131803081884119772744541353357181434012610596060298470815774927623945184655928942772165767118275890907052976964860918579165005705272649889892858193065078858738450936491471142478140925692840907136611427447200082172618775291218174025651698927049103259847189599718243149904713968636944597421387467380656464067576651501917591692959987920999564522943522012108125352839203900731810076476928543282868948134549464256948242464168116034656218580105817402313696968953569481172189615644852031570756439379530454394627200852907699807670227614692907532468702012177292668046529416370143018401504956969151459558359601483058725325728531114038733591846557959457280727458747931844517372610500295277312293672199511904563944901008420236622903993258386908960750120763456518094571520338176577257479742232534192743754737306802938014530077665674042570415776244716365821492180399831774402218904232031957227020645146750232257259527207524452087076577859359871695581453748399341163458592036751520059837485127927279627082308086804829776313830869319775750896503032247186668394721376263892080969148422693454023695322381057697508089139392078916069790545954494906750067648129440905786024793117318446)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [232516635046379157472304901595117945069555821965976320848379790502770221426694,422944492098199896176188228550333194624944538312557431070802225351,36749967916137334843592,34831578539479455082697,1238086334215693915647080966346,459410260233429169751369931,285340291827831633759873228,51628990840523216185315027943701390774932488104642134458411213,10304662518261697237137446837463246,422943688482124055503627889861451973527903440795955254788902267087,3169280050826692272139925956816,1257898205234768078945442572497,10385802025136883935279261779667155,85080733846238899648816541357413542100,10142413171556249846133802480871637,8276074915343749669611879468181718,3464762924773918203823636561244346223374290812280932031383638171887831,3464772787957614074548696226011992309613566896118503001305078909806808,35049241881443711800614141754648793,696981373615767788966780207746581601233114,84416120105873029470470410794578520283,85080895838114635157125884663571359964,422933242207781001725076286118707034060825364316462591729420118237,249922448483093774197918239283424667870,83086648671663730686843616574586759391,83086648671663730686843616574586235104,680645826567266807663659079829286663760097,18421373885451976025779508284618478049950410978,33797804233626825140452,232510008790229278609833245694077517595250776484564368918959800740635205740776,3464669120166141966131824935884445362379759866893392579012172807317737,7850815194895731525790035860021832720237734123,2466237717670549623838492698891,295005499630151183516182797,139587233524107021248928040063355519183711330740529,15603482558542301187047054254352402601537487752388559307845405155331608178297018296666,422940474458850106315794995215746463062666815015816253076637919707,422940474458850104854248718282821388467591002964995853552402213343,6302196416374757911638562174420163543676480133791442971104,422942080612226715001924324950006987978216432560804174205213911546,220045750990090086726806011,19428793780026001751816728158131893923267200509386939983446374059609009185282931468799]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 82805068037242561143346740623426330817113792542288900666033596999253692889479151170319793801308584923531823156835288078681874699178014233260873169558846464675963951638887108990596695754649881916735987066507696254009465180441716919239041740833428471043905106209084569296024683653386233029050491744395086353499711712379509243283509578815470449387113698080164617381790690995523553200535996588819934013454673986865923374544280718239169087787465741204967925517894003262170097783050478979458543069629521820749629615063416897102163977472373545098209655599119401469768972350464972529570276892971794493531859541667335876483083528089923880188216563190236964107309994272677399128877668526051025775232651860477871710663966273490882193077386006792939427739281096774662994249372590389721871600895962756915947146062818662126871984103243563373853212191228141783949531921861162364069458288472001156862734800531288614303531666835175539788327194139733471188926967395563149317400378601034207255942534340526295484862498332649528639935836025680238399035907005129233382760609296361100683943064802339004845787706950052828122741315853720479454707122784086806057255934128424549282672107630261987421187184329924606209824713796162234982049728840894180986089521675779811515767016341069639078535329739358009302911161113160298684363141908328223527724778142934540751719512666791328094919798192856832052076231362361766804650117881755662763484383127293177333664707022733491766039259085349936393541460854135522395496225843694341853273826433855487290233371443848676727034372095891258895102615821114456993560108792591411876389741140492883709398514044628797432856449948330198890595251852437596919377887945821442344494715961818966815792663787538236951636317816389515695649997398808550122814139611748291244056615546446483230801873004255833594153248311849292072338324289477546388982305424679824248350844421483682704083818016713266678761370928128865588680675857124754442507405781796354499630692703025707562856815079440745435904670351754457690940750170732937860352991855335979626157922648547761391643102421593196148930544616712158130310604900741777786884270903791744777970894012334640860675060614384254343446780458006381204358709987670483740578264839544420904005001788488287983171103910152963274289533413881543661159598388582227843958904617572648853218952386505884207370165145654744849708699655081806347949450202371699017568302064329851295951286097968214604095165869991751556692679821414310168074307685795380601341779615148279578578066835437932104759325675910371540964397861536259950357121816570058257294437736528650199703390068129117075330521167988027315478509899074870233338149528131759444805287440901767852004238284772024582951861483113702254936926788290215568529265578962297651180227739147543708775018823845507015634798395463902034565646742859342100025609980596001815111172802393763242848594517346825921709442435030824143094127737396444641554991200350859707433627395923466925394602882280613795980228792633381791069222414163391809676)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51628671949734706421133340447998652309258323095411832149420731,290169057346855454622657213,270825063713431874027039497,51627593042942017570542683258275488712686112696460102664629046,2047287607698993388079977440638156289026872,51628696580423261905084496054792514228598540588310293191240509,29856974733472189105285962174606143,2525669720921750189604904676160,18499419642818473251706704196447042,422942282386827364450079963468032824872450480492650627837478218566,28383405286198231337552500550000038800493665392042908882735953951866137420,28382569432401034986551909874765354639183735211430917309834839828719676256,46773628239752292383957390440986678146783765113698,85080734004733911041550745019358292837,422945696222838270717189606602567256503854347011464894049084681168,422941679171978741901684541210870448143593377581546404361911839698,3464771154706204543100072311412368015010580230304731957930618338061294,28383405287834695715827350080005334501065219711778430330055688608075918335]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 904748998068202643514481611981075059149088782713303504176947576367571158378081587069834439227751406061165492741648187216527047841780340630199607453986972916739272721508432736716534334829637412772145371086405097103341540268849394584809679010648416126464626785136602360190637395921136663603059636454706045478254518535644490388177900564443698213190838814057214112567231336005048576319537728527289733846362363517925328654018413650741420303948695664306493591127501721700034600698012628927138502021729099679067725193705114655703409200586942795381471079868734216743639197292092600733165526004152526848660574963824656520929042427165956518921021903587923157832614976352627921172483242224813702499931736296081047487517434283732184432158742367260883692817005626029633264800492459597975105214464961149393686688195240018015829734147043074711399362496025701729173540361058934816709851804488669920028451758125530990066677826893760924321851323608414142970651372601411251752421545838074968328212489642961009546795501461962589886173054605071793631414018775043761788215923528420385245647972849811694505749319186738430410708527482913003216918272419180346410425296929140520574501181848545139206055314894560815921927885381298697110276720781468327225985090309688996071949046275845880413498071109881148893218819470806393184840015709463655460531366745358053313805558947963514181257047605254701537378049762566055120499560809406934896156694150412764532704601556037876016190465638284518326585805961986419632061560184492164797258610328592403399955080019233205953279130445523970740130706079949133719996464310860136641157782489131982448645611457262542141666331963263234746119174063522595719806618319159284513875902917561891161796904004599521415031428461032857990578233049675506657901442452097486405826603653237814751120764986570181005906913319355920169833240994573883104263664749832930275625383205462094100781106962622563454062725301754030589388171801892788191542729156572937433506185076169033403769109797889259681165973362878983729573038817947421465742297250363464761008708042839815655225877324155206124663013940813876185067860961512766378198516300850402928075624493081828514795972133052637267023893647906369790383672303822894313648352659307929540555866564953248252811873975088936463890474566195642272588874989567587983276627176100889322932286908635564907249563269984845706070520252908939619346543223286177252115297366013181152356937203336942555132898596343410978607319921795174017332392204596110342258406790433466520924136428942079336062436091897770246770162093025591272193545663200479624509279036467549298813988097933250494128718000306140302079774775983482594019705921769884098875325458345316496911323694017963578987672425522167542440230933565580746516149762517846650784060396247027139403276123358196843728188373051719680356679644027575126461325065869221679821430480884)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10385831787687245000189298854505629,6302196416374758004216636139926207118247816484666005695767,85080895838114635157125884663303548195,220045751566575029627956516,304684285605361614123314469,276875449258699078823488806,24502408619624691962260516243975465,3464764572889749846960038477536713133873119659739754369357920403893548,183777976041308259002789167,28383270394305591498235396464628842028389002963302527086772304783705287985,51628500280302210132178001463738746580564497833932276884221235,3783299521305122776650426035509,275660766541468859901914422,232510008790229279213146099203819981639242722568284160832272381021895514828093,301058836564314606005333310,2386991415808124235677608488255,15603482558542301227533048583599663428309634104997565360213998742949249916417499475283,1531978877932653115405195447152304031992828011086152810022612760443019191722589362371069947223,187009140372638319751610772357458988280371955131915367445256297449770923473666977038544217,3723878398533872699523302993242,275668147256834132020079963,3464669120969635583030551154996914838125375418276255939677017588280677,80426164161791442316270599013317651815,422939871072415858889671017533741552728016577203513030649077214577,1350402616338358482909352967107745107062130,301049243176385011509767540,1904774467147267808901228320175742645953068818681937638174360263241332651834912126,167502525319324692124102191981284437377,276877220794718876200480137,151547082870311855256734943256079805837,1904750941136160516027690017859651402524903427381910552806052288967203500772306336,19797969280834093634738913020620202,1241457753841476717247741736589519553342891,25385314061759374732716,151550166262041909050046737076446342573,252571494337839955330280902384207965614,1548275165743329004095343012659579057305774655224130096175218255140440325581738106067115486644,232510008790229278609833245694077919177471657178178919759310955309501133008311,1219710258334838891068355997659837873008058,22717170333585490824870647099403708,19472975300166533287449279930707391,696982703249649497591336151901919766654400,3464669120166142014032906564038886083260747194766211224123949773139393,232510008790229278609833245694077606923464122346170984916026153988865095052754,383169562539985425053913739992918777233044778777980383,232513653047101767890682017000371304361766157032951475482523430954098347486688,15603482558542301187045408347962463677370041328782325339264991030952761920073201790436,10705305155728200489733847809599589240525958633,422933242207781008669216299292406058837846979799693497705603968490,232510008790229278609857771610504427390011310405703377504944017432086092918267,287759176754980183470484988,3723985993965034267629716254206,4129922732305083303416121142783]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 40100984732754224437157313904049630308376547382057831229284055059867072410576798875053528193082154071014206515971183078023967528114818266729794022076205440990232121259522288573187850906224560967192344712970161244437449416148452666337498002217748619929126845387188949355784977139186665357256604147901588961410664126913305615347920733003476101769934841305848930267237379410941069216937438953404065824536482907357950932481094655533204363617412983276306714295656679101982784277187270544526008183816139964915154384942211228893490819820591754331476374429882475557155177138975300347638869522925358413923489541844019801133500620746878110690378700299167878344763002438727169016033789077882636515672029393193930208109502137347969609457685743731372702938430010359006839161768394556038258310594474562269670046999763434131715559287298341301153200487179535108266751182409920527775054515399744206468590854246772161971559321030903617093186341665098645998116878303932402311349460402423496398689855610263909773556310599991459075757482629273467776590708324408510684845300987207523695459078440090202616411032668110134575030838407172832212139336014521141676496985887349014121507983134129225976820610068728349501271695748830456125416529838021181440806901596373046149794687472837836828493151154277635490849581227010761093774313900249774835742614046683326450917941753010386676115709184560040201978919533284953626304192104139384585568021925007573347957703663344199241298275842236118796034007574298263725651895007655016311958995249224431035802539701049964452327761953282302525648120539794513229762358452135426498061590099359841489981575901126409528306191552258434728043598674805339729411069258704283894537958386294057616831127141792748348397348568716693818056554043373609283513758296695601896618866367390292975153644696210661234151901108377662670575009309023949539865874042597554303821939247534739013237326018139015168753047354831880814760514383865396658890059720983519406229404521731157002988398750445095562503794521492002986819781843945051806125541517585861774324151732302650516450078054432748509624233078072601646315241773817020543307672767294688243576781041859282219563884349301667678914122785362416723311594193232542721879004419616859361843082865446126810796139534956717236590475738767931211911547643049868484010268738614643533942250846915189305663318953634155207866369785279588295885161673099232078293568848163044793451005014091285144732109164269687313408192707757010526141951878592984398133120987004086980668867258233733977746215369822711489790303881579082399226391908708907405136984471749268127628444654129036529244990953517927447338778678662801625454501845083318912434069547007668578486848749893707015479090351269006078482541891358265873129546347738639298357085486135786520402115573582178061762621343992262381784406112476227825753750358815983850957525153371856498414220790843605207905338108089770080597161842825999123191579484676145846924886207582097593339907090642549793914832289666362436584340418889952855303406320)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [343786148261155621083594538437114397583497695999870272968639650929664200715972,3070159005391055660314035695301,46773449806549502104435078530350984275945426693922,6302196416374757927991389754862988020452631487566528294691,422945897090096796246327313924044826992744614063177877681221840676,459410260233473144847773477,769311085983246815385566671682143409264968963265048371,51628500310234129441537646173970958348024446573946497856876340,51627593063896297697307696814728206888537857206193941210115893,51627593042942017213714411242051361875335839905078816663318326,28383162567684164582307971420235069843865561255964329165329314860594278199,304677644146914148392283960,275659882268902548737273657,422943084948504376871024928297036551747339761377713941149410832186,51627593042942017213752538153268458509776276254892367926964027,422943086052041848615420475938566878826571381924864809772161871676,422933242330383647286048554287106681598601094774533082620116250429,3464741524375483851935112455890927929189598437295242518210918772289343,646734918620276916583715031846371597932835887390042348531054948162,35421856179289668890436,422940674541452954527931699096088262265853860545952196105849450312,3464754688411942427570126000573995969862448725968838626317962591514442,35418919665189675904846,151550165796571614885558014307810455375,355559865068904988055402359357320136914036841915066958901866092348586010259281,3763492480381300654498920673106,24339485793635942417332294083850068,28382569432401034986554903761047903751412204004773288008844149077736075095,25962752094399687247816815367073624,28382569432401034986551909874765321977393990781079881433056803235536449369,645089414062955710541560062663814247794319675502820804926653771610,653316936849561740752334908576601000319233354830988704243396816731,78947133620639272043910526348434033000357050057756839024439132,28382569432401034986551909874765343758124254231265033261566076145283247965,28382569432401034986551909874765234855802895053737029697781858328511655774,28382569432401034986551909874765343766100758228910442684219874333149802335,28382569432401034986551909874765360099654370433951852189742750637749088096,232510008790229278609833245694077517715044128157451611666707826327759542693730,51627593042942016812143101332849474624321187491939124037726051,28382569432401034986551909874765321963435798652070292997427306133927014244,43403303841419065924731733319985368275639425237871285122864376874879856485,28382569432401034986551909874765370980714419311684326210750145342745784167,232510008790229278609833245694077963789851089737466712800307393809772369063784,422933242207781001725076286118706384756312117906958461840822939497,22828264205644326141554049360041380405319154427739274651149098181662755905490455015276,2786653345415567155951422041020676319008647726951768509220621739085899705292337006,3464669120166141966132190400518542935240704636150016364218702986391408,212688812456887237235283544189514461041,1904776276398662141966781911501212553433302529600532428836333389259624931803443063,1742394604503705611719720784614390651334520,165508683375167337294772764128053964668,1904776276950855764665843037800121027144804998119628111009235281976617831056191366,1306825201911056580880101240021455266033545,9991888187761947372484988438464209690196619151,85080895838114635157125880259350736785,3464728366766900058966004831150517523184108101291853999143719678160793,1904778086533372154463389390151006431240635777388531697715169799456285282779705314,142170746155622531602117058170703752615333843070075774056217756633807875369011019992436448989204094960304104967215896532283363963032105005037,1780227933063157717968999115258924984094014237511590975240262050873561139862175015363009445763830066457453638590639498628995150917631]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3939440425382845615929281822440811731717813940629412475992955915305129021341370524988151351951102827828275733500457869490687664843606191028186658889879626210702978130717980705924725551045288039648785625972686248650702670370392944355266705676706994096387370684969469177111447778469973984625595245645212844643607976277893720889857184557811167996984244520008780236205740780664613152388782156085217967358933704170820579031311529324316198139046685133782477182023401511013979912407314479918652824060624089378679791334098905474440311296514080499769601517715478470080677464185373702528570630219134159538905238919224309575811671179002352275710359898813005374443708405153066328678472698786072906983020319302929374585976389313973708381803875637384245428448407960615711512153114741891669730126852371908348656373560576986541721185796329500040022446826311036238051491520548297766146544642253432575612137269102197755285754639957353812887526279920072662863848944699000079503333976038114588599343680973911742961710180764045149436867041341264554216694924020995643784800860010079272753106781738486180215599821164710367309881202965834245037387990288120553624729415778132300436136414092978818910901071517154123128432671161557759589747569031408715505425273313568290939644186333050660883795755234011225401041248263633122475837911546081183037502396362716787860270330840988787923587478701356415972025106003100157773631070882832198886043055843923709305375043508382561298846849620749433750757213734029030606930378766069835041815119999357257758626668620108591725820977870339291084247647291415652815043366599857087301593166535154151643129165381735008385309840504323246707985134303161491976915348222434343199580252453366340158572015561612575775971653131774867684933328389274012193449457721242253881904142058240907084975286301301234593359970507954675855405826531410200035003840030314824614277085889644651124467883082576961420086436317505765640677246090094582314170288460279923093389920836558562224093075711279179010698257715264659286753103258543886551174478398545218845517223747373959950877932652604636885570942637805808409645141125054942810726437847774225178708819924402019287678264085449152889001802052561927066666080019540379089632855833453851577029417373497181931276730868687965009010311185085892053605354621209231422332952764482742645503133397632335896055601426161007505170381635154385079665213014423189506237669118989869137232583979764040043811690264540176488917180473835518146102175462202495403295725668073198827343560322129258707565955976366405179737877217685016648532275201020612595599307685618661905232548396879892088791923557778488142686038212302106214242518760622266534286304163115577442555236471134607629774559274554620108654137835407944978203840841775484272575817810293964390766153584174033816675747467251254518836215141457444668835993329678455260536777750587015345112794182263566254250763108947670187646788471788615402071299783817178211597269681228312006079682478309689817720809895229582843263977651851871480839177000987159683305253043004427792914996860365569704161269584051159011437831276025737062927133625683181)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1904778086533655233903394594471494897916346859746178960226382565898272813291057303,25962742157029449979536208705663135,1257898209957242648199701639336,41966082457606793969569447467580199191615745230089096990859828596369698995,526613085935828875506536243883888775489190099263647975943955198133,295012731564574978445979830,1556484484352865647375412738246114961314962629098584329481359892599644218949191814676543877311,33059411797997385593024,291380788044465580995555521,19554461489490527630727344280219843,33426678756007510029065091068244165,3070215825937757376390993588425,36750202129710532735181,31879811257309774590158,51628402230519514024618044132536810635744211084413210675032271,287759176754973586400719056,276876482852898336198144209,280504588657459513487667410,3644641772358171363414600102099,6302196416374757911638562174420126062253543434843031777493,6302196416374757911638562174420145405066657277708336017622,232510008790229278609833245694077963789851089169628560076451520203949209465048,3464669120166141966131824935884440045467776726020975306305488582258905,28382569432401035060198498072501672244237421427896956790227171922439745754,28382569432401034986551909874810026920276168034405799827520772729350303964,23071490642741009860715093005017958588290371729492617498334096786868516318273344549096,422933242207781003918756158604438012401110614863603248651169607931,1238076662218841188254977274114,3464669120166142002062478697075810363762213751281498609958459511058861,10304662511008142319449672326230446,422933242207781001725076286118702896152154564727630813024693957039,3070159005391055660314035794364,51627593042942017079909948691255263632032333700457396303737278,3783299521305122719464814522816,280504588423245939216593346,51628524896018778315417498642419464170787896587274041714192837,1904776276729676335875845809995616509126287008847138063285473079903121343654048219,28383054727897094245237723985119363790672318255314042248713564642742055400,15603949491050642108181411128564543238561169696882134726941172296487080837466106540541,13827703488816491987621147661921113778814661119]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 818167516161486539655699406286114556492832436793065901379949688318426010457297959925575490404231492793708642221875557435852991444905962039445535790518022708193413919934839977784527495063434838962238094850425877481640992022017044456012472789276541572594830282126507744640819617399009507979472100281855569380685930716592080210144897549630127960645825705687286447634835743669630279348461912348602270183657916001000456979617616802104157528086490159904631612040260903748787712190807985564273319996309373249004722042654087024836837150450066118617481429864661383536726886033579845682612702749695170854222341094932568430314071312881990112207882303451305399151318602527081655438751972920702290378825215184254257590208681391748462088636051480689900897042160051860017268165822833566855482005078785734923798608783757716616512465026507823558826713275527494324714402370564184688152143627334442496430071405433043000800755272563878673217012020225004347799504706062365050771778842315416654749889598853424326033663884554290540251781054582851512088854457241623049596381593377613994072984682763284131188732228178584392508543655361454185478046580657489262857909624115246090799343998950879368860862362960218816092941425846477263310911814875862432771780771929708126939751795670841445148213113823840139599460065526629317808010796955422522780001258680468830241022499763418281791803282783438681126023488177671871970969910480304480831436347522321810813213086059931583694281843739429192638816262559736386303661776141373832978673742662706842156411173458429162211267954786017775930122116042776017486584627381999240413636924327994422110538992712492540652503012520274245357312803830652477044026527774910282915691579720060633321225990868696696135878903300463190934215867861614689177483419027114655948265477891380268536883526407835471773587913341572561540420121900989919513903107883590035673702424724041107301335863948286984899571170028834043899453446576365373603121036892589774644044745903876224319847661734029782076435447152947285566267117950431649391849248050016329227692973920182721031018028155984709523093914586068821234015963354256126777363764708924001093986129221197639998945708296303457706437033621969225446047947043112889480267197825906465088750563429529264058372989433327127084777132371374047172410916649605843618529541382993159883766851214942535258651199438764476375809192863933502078448240986712708748450823469629034366973269092527279830495238782879374699089983816332167863527269973608018829806862753978881975480020030067018470964408044119434289228702835968930264395651057017835810348927280082880089082464159772670307977671346351352193176103026276649763137426483923286692499621550530179589989294801712981709241616673924001517448268272976532436460663672225759903546289269411623295020517191976041163246740475370283896230299455993239231624662126912731550509453490349967321046252513352658338331365061234585631179938157248752357155779998010140597613960912257)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51628500310234129441537646175512441289786569674210400782955177,51628990873437328203002182403793553599076988284393730513744600,3464723423825230716024184975772525076269356127593057241134058751931104,6302361043572985695495139925621382756906353126036820898790,51627593042942017213714419882033334477289013779824708485559272,28382569432401034986554903761047903725492014678241516080306047061836346345,3464771155511046711166102550358585805120213996153740402403033182286826,258615344485521197302292424119272656518798320456550497234394145235126674945038892760118136390984842820716924225023561366953014269,189001651345334352778978041897107116755274725252659458122527165507325495570275385780122623]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 495915604975929626728680539596067422495423200100403589218177011096787941291223015825491991727225945001613127652426661737341272954499716066803408423524358064412569909155621725896040037774929090978895917451577695029454027111020280249907792117542306735871772474473457708493091510255729311298852873862938891732711595024569946927477335441798841148511166887635660770111894725382311545278668320474865436155222187600760192991971457236043476976025656460253740798030977581373984955018926213223999584425970955500062099348082748708091703067820084671083875424866173051700292605512238909802185753626254233161118491070008719182299813313142225168622649497033633873051366358746784178554552044573232505536026190595757141481268122511874309344632299210900649812287616271110207878362867843447852132550478760059951847358015692097315828186766071150349948572087004554318058920903734071329580927775797539103979278211039396767484243274358556943053688571532963923592690436139593332259750240159613805353155786219600011377541385497031080248297875672301981442928029686323145839817151488436456171461569220175151884035114981229356051323757098687617430504449753042738463002691160242052592695547186854227525673940844942387896186253506550083224293123140926642174685224574650617666381670927008699956149671840319783671367618023031222882217514329556134397168865680883054490395882258700413430957714877407195166829880741563224194000350319582148296209939377471257639962092712642960317981094945991912987329121830629261698791377452250918045891784812750917505833951709500800695501006458375130694186589368958142743048659863785337538154276488386569115018057187218501429548967631781398069999681739217481344823735055969276079336490255521541353577971184180389633754603175763847050213230098966297182969566210712189035277366490036278243226899932801010039160389812686860885519610929234583924502557986846269267885100997269682937873754491093527995695010720292713662077151577902189248173647542037172879702937240144338904990316217204394935186873989347762536764992557405168143797751357073249132999898764123605987585419138567668424399076463413628256777865707697412204257362796167328573899668968988607806361365061125360366995018229103871605120565673910445308497744731687021995156206405742627014378264123173728723837083954698131273971500953985666774879914148904040432422146779435199800476022751493474188644775636907134410168471004980802254988581993537087855234975502320878761408121856365096373313578787326145107189393074079355599122182208479525522678897240741447478245403837293405382966236698198132024924582590154105884114058445783202669881170517279614128738486442379938539589832051601031663823526040957007213870190620916739444059333313570561100252402400943905676797608200038058597230297480098048991619266528212897482147140053657048248053269109638147423469932413882079720293284508765947515360579273212895182335041911656847404825)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93910044675689308518745931601823894417415787689360]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 401 s18 13312 (Replay.Compact.unpack 401 13312 107355592103117466965830394191957198405130557076995010566802858947627595954579614156286033605597524161891535376389520005868856562021988159257822830882534193419199971630069210163233237608511760520455914810902899969260219759260158267684321225051238614546475665490827114044777782725947683724821565714779395815022201845374555459739954080604555792514622558236122376393185473865387926923185946298487956108827947068856203031521613848154144280219620381237128896699825115281580081733600864736956291333512017986436082658194257861872309610775205539038058314237768067950192235440399848935513555198572002253775985888325601451260641160231225313173654597459366793068510051283641904678335715777258111048502005556999054845889846856150369036137707457416615941847067505443248270565335667904127541385575706453423310380643675462861960904776224773925968584614704140987354219872675538542227429658987123793902974240449511929722236477553003084380688070996665844983157360110722706092994066979313888404400999182697661866601346535918193954163892665121310194821823092245021133974510981357313993270364055831952644774714980511648658753348296190272974099076797087963312253919400587570612305150492279596308843810916536416905434751069364026088489825209030423406770544407398739127592021282813801495075738957102770980822087839768901537974139610184494032693911121752133522872403438463225240547996043348812359395635653475770553576918385266858531066132958013949480717943749177865616910585608099934124585897456244618875988125087733751364435153419837850146205496297315037063993525699516043903436119649335406594259676431753303783802546174322854212395305675627420712788253187806201744078777580944367977778885150428345144026664851293927374499064423312411819162926014583249831694659125217424668037222669741494715727647923041599909965056902043088785421579013505593442157477538351648857712054613798510952909780260315069388810898027360425412151621554716749336839371866596672109725617105283179664265411158013477319253713052669823598588459984913770930183664555668846816654614268306964725922962591671571240053336586684274663525540513584766889454693370616217232517439684774237604938284661976143540933953385943069039292172620823382682575287290810809347153106946109263954731958381363055505455204497200730392602818836069794122691441066632)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853428266726099035656074425204356583023611385875458324168704 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13712
  rw [show get s19 13712 = 231584178474632390853428266726099035656074425204356583023611385875458324168704 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853428266726099035656074425204356583023611385875458324168704 : Nat).testBit i → i=29 ∨ i=41 ∨ i=56 ∨ i=65 ∨ i=121 ∨ i=125 ∨ i=127 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853428266726099035656074425204356583023611385875458324168704 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853428266726099035656074425204356583023611385875458324168704 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853428266726099035656074425204356583023611385875458324168704 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=56 ∨ i.val=65 ∨ i.val=121 ∨ i.val=125 ∨ i.val=127 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
