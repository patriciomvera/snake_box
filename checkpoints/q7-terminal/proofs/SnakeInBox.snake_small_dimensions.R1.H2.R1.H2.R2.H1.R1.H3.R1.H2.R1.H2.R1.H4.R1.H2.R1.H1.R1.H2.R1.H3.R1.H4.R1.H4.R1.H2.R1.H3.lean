import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 2348965891))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 84122371432581) (leaf 110511187370117))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 1187857) (leaf 44531361898505)) (.fork (leaf 44532435656717) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697043081)) (.fork (leaf 114910844559501) (leaf 114910844559497))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 1204243)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 28038955950083) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 15944596496389))) (.fork (.fork (leaf 46730922074117) (leaf 83417800140907063963435012)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516071190675) (leaf 117108257235091)))))) (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 30238650327059)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 87421443301523))) (.fork (.fork (leaf 118208171548823) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 18143619768329) (leaf 48930482233367))) (.fork (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715631349911)) (.fork (leaf 101715094462601) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 87421711769747) (leaf 102815008792731)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230805) (leaf 88521223348365)) (.fork (leaf 121508719730829) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 35736342749213) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863938201)))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 54428711542787) (.fork (leaf 94019318472835) (leaf 98417767637123))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 29140078338083) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 55528357404677)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 30239724199971)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005338443943)) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707362447494) (leaf 1384489)) (.fork (leaf 26940786663461) (.fork (leaf 22542605918217) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 26940786663433) (leaf 26940786647049)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 8560118009301034123428) (leaf 1400875)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 59927477723179))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130303739125901) (leaf 97318390243469))) (.fork (.fork (leaf 130304007577765) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 6936768500368374268044)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967)))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61026049810447) (leaf 61026049777679))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 131403519221931)))))) (.fork (.fork (.fork (.fork (leaf 105015240155303) (leaf 131403519221927)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 62125695688745) (leaf 62126769446959)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 35737416572945) (leaf 62126769446953))) (.fork (.fork (leaf 62125695639569) (leaf 62126769446929)) (.fork (leaf 97318524526737) (leaf 132503030849681)))) (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855301943827497287824)) (.fork (leaf 8855301943827363070096) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923)))))) (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 101716973740181))))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 101716973625493)) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542169)) (.fork (leaf 35737953443865) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (leaf 103916399583387))) (.fork (.fork (leaf 138001394393259) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 35738222026781)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 68723570860085) (leaf 68723570860077))) (.fork (.fork (leaf 68723570860061) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 68723570745373)) (.fork (leaf 103916399665325) (leaf 103916399665309))) (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971869) (leaf 139100905906333)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 34638307647519)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 9371810785588751548590)))) (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 55531042021381)))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 6912925767) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 48933703852103)))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 62128917192781)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 8855378520966094717072) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 8043744303020015894674) (.fork (leaf 51133264076883) (leaf 51132995624981)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 117112149942421)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (.fork (leaf 65426915254343) (leaf 52232641470535)))))) (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 52232641372183)) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 48933972287513)) (.fork (leaf 53332287234073) (leaf 103972048137830297584173128))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977949) (leaf 121510733455517)) (.fork (leaf 139103053766813) (.fork (leaf 123709890928797) (leaf 123709890863261)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612319)))))) (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051153) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 141302345490641) (leaf 141302345474265))) (.fork (.fork (leaf 141302345441489) (leaf 141302345441441)) (.fork (leaf 8302034753247350751392) (.fork (leaf 1859683) (leaf 63229100073059)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 107598678076773038304280644)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (leaf 128108474179749))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 56631493189671) (leaf 61029808136231)) (.fork (leaf 65427854647335) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 57731273498665) (leaf 62129454243881)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 136904835916005))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411765419) (leaf 129207851638955)))))) (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 139104127639725)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 131407411994799) (leaf 140203773485231)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679219) (leaf 8255365235)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863)))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 113039213253971785714155574)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 141303956300009)) (.fork (leaf 141303956299961) (.fork (leaf 141303956283625) (leaf 141303956185273)))))) (.fork (.fork (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235))))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701))) (.fork (.fork (leaf 68727329366109) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 9408965512754617893054))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002337)) (.fork (leaf 141304358969569) (leaf 141304224751841)))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3391749)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3293455))) (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3195157) (.fork (leaf 3326229) (leaf 3211543)))))) (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3424537))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3293467) (.fork (leaf 3326235) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3359007) (leaf 3440927)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3309867) (leaf 3326251))) (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3408175)))) (.fork (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3391797))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (.fork (leaf 3424585) (leaf 3490121)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539273) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3293521) (leaf 3227987)) (.fork (leaf 3277139) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3227993)) (.fork (leaf 3277145) (.fork (leaf 3178845) (leaf 3211615)))))) (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3228003) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3424613) (leaf 3539301)) (.fork (leaf 3424615) (leaf 3539303))) (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3424627) (leaf 3539315))) (.fork (.fork (leaf 3228023) (leaf 3252619)) (.fork (leaf 3449251) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))))) (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9664782352))))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12214255623)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14228185172)) (.fork (leaf 15301927012) (leaf 16912449543)))) (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 1695883) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 94567664025616) (leaf 95667175669776)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 94568200896536)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 125354526933016) (.fork (leaf 138548666662936) (leaf 139648178307096)))))) (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 125355869110316) (leaf 138550008840236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 125356003328046) (leaf 138550143057966)))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 125356540198966)) (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 12482895930)))))) (.fork (.fork (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 125356808634426) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 14228774996)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16912449615))))) (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 0 [9, 0, 24] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 23] (by decide)),⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [46, 34, 58] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [58, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 27] (by decide)),⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.upC 61 0 [57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 1 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 6 4 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),⟨(m.bitC 9 5 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 4 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 2 (by decide)),(m.bitC 35 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 35 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 4 (by decide)),(m.bitC 40 2 (by decide))⟩,⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 48 2 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 2 (by decide)),(m.bitC 50 5 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩⟩,⟨⟨(m.bitC 58 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,9395867649,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,81366276542478,151735020720143,46182978195472,81367350284305,151736094461970,81369497767955,151738241945620,151742536912917,327691245096982,362875617185815,433244361363480,327692318838809,362876690927642,362878838411291,433247582588956,433251877556253,112155823804448,59379802542113,332092513292322,340888606314531,464033908625444,340889143185445,464034445496358,464035519238183,85771840229416,94567933251625,94568470122538,217714846175275,376077273894956,393671070552109,499224186818606,23356280879,27651248176,27651706929,55572729907,57720213556,53959954485,57720410166,62015377463,62015639608,57718050873,62013018170,178140481753148,230917039886397,195734815412286,178140479787071,230921334984768,195732665831489,459649822396482,442056560644164,459649820430405,512426378563654,398961164933269543421546568,55572861001,63089053770,55033827403,58794152012,63089119309,63086891086,34536232497912903700560,204530908565585,178141553659986,204529834561619,169343313154132,239718501879893,204529832726614,459650896138327,521224621297752,521223547293785,450852653797466,521227842523227,486039173369948,521223545458781,21745864799,25503961185,29798928483,21206896741,56109797479,59867893865,64162861163,55570829421,408630210234900743977504878,32174977212080062009455,195736426352752,208931102888049,261707661021298,208930565886067,261709271634036,208930563919989,477245765030006,472846644777079,543216462696568,208932176760953,204533591281786,208931637792891,486042931925116,490440978436221,481642737930366,552013629591679,427975384820241810414702720,244119770468481,230925091967106,226525971714179,244119231500420,261711417544837,525629111111814,512434432610439,525628574109832,508035312357513,543220758188171,239722258862220,244120305373325,525630184984718,521231601340559,552018464051344,521231599505553,525629646016658,516831405510803,552017925083284,31947657365,33021399190,31410196631,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33019236510,26577834143,26576785568,22281818273,3664450022650534889795930886306,66311590051,67385331876,65774129317,65773605030,65772556455,67385397416,66311000233,66310475946,66309427371,67384742060,67384217773,67383169198,60941766831,60940718256,56645750961,302267762492004626020765874,274909317206195,274909316681908,274909315633333,257312835670198,556419732115639,547622564827320,547622564303033,547622563254458,556418656276667,538822176313532,538822175264957,538817880297662,279307900653759,279307900129472,279307899080897,261711418069186,261707123101891,560817778692292,547623101763781,547623101239494,279309511921863,274910928015560,274910927491273,274910926442698,279308974526667,279308974002380,279308972953805,270508584964302,270504289997007,556420268658896,556420267086033,560818315170002,560818314645715,560818313597140,552017925607637,552013630640342,218839483159155665702949081,379611858025047785011482843,2317670402008590994683928187102,33946116849130403926241,295012731564574974149791971,196734912055399041382967610202922291429,2416686261896018120986900336870,2505885644570463920013420826855,2525699939344351588941450088681,218841106616742743149580524,25962752079892577304352679485509870,27451673835331179581681,295005647204103767823323380,25962752021863695240977312612389109,311907879299243541086212343,23909610725211147211000,2416152826,4026765564,6174249213,10469216510,36780085504,38390698242,40538181892,44833149190,3490025736,4026896650,7248122124,11543089422,37853958416,38390829330,41612054804,45907022102,129756600832279,129757137703192,120959970414873,120959969890586,129756063437083,129756062912796,411265941475613,398071264547102,398071264022815,411265404080416,411265403556129,391706724319651455163306274,31289353326164871090467,33650536567599693697316,394124871286943072905269541,33945864629959086248230,191337842970919,186939257491752,472847183614249,481643276636458,468448598135083,472846644646188,235322603573549,508035851194670,516831944216879,503637265715504,508035312226610,516831405248819,2525699939344351588937154597173,110874169654,86178107703,26714110299565811962169,2476177510334501902959958921531,220047817025446136090661180,379619974628471217820340542,257527913381994995692802368,2079965361398734984301899256130,276870726549865660946780484,3109892780192054758674024436037,111947714886,111947911496,110876397898,114094936395,4209126706414113260082641113420,461828554846805744978694478,473913975381508598435877199,2476177510334555939557612818768,494455678061052546466845010,24339961177120204072243441976840532,2367220645020199975997378335061,2060145022143449308805405741398,102822875479,116243075419,301056917940763964056211805,36750364204313750999392,461828554846805749273661794,295010370147117758516138340,2228553225847193157073919119718,126291426936989628764777006963582243177,252563705030938630862968033646086754667,102284235116,110874038637,1709784646780773366659653855012440492937586,102284431731,3773395991840173693419877044596,696981374102783336584288512231770890441077,30551231273664879989112,113021522297,2466273990020326973536880857467,110337495420,696979375635865440794415236090395668844926,478750269027835068952154495,484784271504135513069195650,3819501137640591748,2198811231504886504404969623941,113022505350,27747218134252147839368,8600633083084024076584563507335565,2466236504464184582819367489935,470287788290532664729211281,8600633083084023788327799076557204,67797605706495997883648211980384342424,3070244840157428127491185906073,302266581756288517379789210,102823268763,111948763548,28883300220580992939598538756723101,301056475002715806500065695,25475914766627096899847914416869792,3050424501049752422387882791329,102286004643,111950074276,4129922732009881355041239863717,3783299521305122734857978089894,3525801946881099906468214346151,4169529558678970041954773569961,114095002026,102820712876,102820975022,1881880445346907620353327534511,33208120860027728302512,297430878405763610013012401,114094805426,696981374102783336584288512231770889916852,3763492480381408740881655828917,555392668548685884668290331002590109766071,3525793483219698919142050632120,25151356598886822673028004585443769,29856974740725743986936144111047099,244588337076039802588686110225809772988,3793203039553154298817187156413,30830530399284500837764638853992894,2357267558304590876233798455743,308312391481982579375968704,36749643318274314441160,86177976777,3080073407070967122474071757258,301058836456188620449812940,3773395991840173693417729036749,70456386216624323759461067773664432593,111946928596,115170382293,461828554846790351815905751,24177890131257704209623073411109338,30992789678531565876414272769593819,30830530399284500837729454481379804,479948568225676996370371038,4288379048182891887777912721887,250273620792726850219020769,70452816175774495827795735522111001060,250275687080264684822008297,272041074794391584348344810,479958604479581744309408236,70457359891139638563532955323616924143,110873776624,301055737186998254549373426,3179217422392036054068375392756,308312981975986514648044021,696982703006230821012279327862065770959350,250275686593869301421117943,25475914766627096899847914417197560,22717170333583424789525594194350585,3783299521304960605267365433851,25151445798269497118827035401425405,114097164798,29856974723800339790473561803887103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3031968242067900011425403172518320226750158815121341516889362609393092718276561367274432433892669744610950079767343993254203933693275839643851950087939377886072503839341728675349052980641933907938125830204564777583930589578116255278722816396276132097807506727985016304439348447620388925020224303969040806647439743268909116965304839058211626583302199128152922767504515541850223715940981912834511511831495252628674564668440677305745380775825757656247244414777522615394310713216900826465148097305724477740402403900913051295523230628532134617535657756508428101741598515752641637602461425227494826014529511594111608229875196561958568409304854958648000874454579247333026253080692183830077243532627375970360925830227435695014883402393593073284324693703508002398439054850427758143532933701330382824147159306917672321443539192390656828968832013554581738542844949854764473696637234637047371114164182888785925998764502644134742439259624162289360790284190136153981594459506324450203976081795735226793737504205889986246617368544030168893060345967854853110741641234150838166086669378698047589797383634686376073464088278805775899475476528575137562453214437408108085375616319742899767082944954837441141004189675823294012893767639561193772827952240399625139455943350222170495753166892695027016334358650712836569020806104937719375052769076553236664289361114665724736095910246849539219953490259983667164403143048003018880713889127264214863833863586937907531014506029892263915245923593449872552924077225763553080360921662721749511620136227014882560176949114302686576076798948062826691337735084535565521016359245808286548958292517847656255976515163265878543157135160914902655368510205212675504239955844608950131095961892780759060033683097911694458159049447560190965324060377514230338677634955932150917048649080550001854618424649767579740447536157397029124429989855182333063944941273162822721319898107227002693513000943946946070661603193972078700916966917166902047807012872930503516480435909143000988290764419878638678069344841881784458853372354443929972569998794037525086661052551898930010319122605690195597010688428958623413518778661716507344927628161848910738448588718167406222885033113503727339523103534932408093022611302262678247966684961894313865906303248447442455194004644403729932583521946935418937648722543616065843980498111728740820862592463706822051443253093624979578926826064816623284792990161602705969058602416974132174960280878042003595820724644765991442070991306480275944011070049818722417154789934184345014548433647310073680239100784628394214122463107446263143664284191072466483567589969201253596403926511444451039565436864512906883531114869809745966014300774892253779336888203662478968377735770723810002974258543058213882276735910213679112108267597322578454816839822840127516884625043381318644771179006660180086828413437713096454973945672735416246699527736272917729221446732456470525356216439590747175214307214556101362766143125114691416083113219353749247653762216510328184097489197192587994330289818319765202314541418080658758750720039493907710614585152070899781163253166372739300254576674245601368454382752373054084747068227745389156775869507728093476148445626977117736343454601156860522654057022212331300092038420959521511227021349688679686026240703037283761457489747006789708136768144469223226705234267102338697801065829522680006597843839966774477565467924758595376043716395293881263316996977732417580687313541811053598228808146114288940211091100942788315874630976145781516494375226893566077369506307065998064755231925357967830839068546742813672991581823642657835141520644950769975351817882991107237820842733422177739629617498031753422097788928817849655900242506070302344511386457370456622726190093544105379389648095287247724538451286751733634000090904089102605142025692393366632127758119634163514594039925993336215492625816077198189834421347620954113413567789443948935725752718409619247099524985376863014029214292700842431890611955682492550483741048030896252582571584739810794565466480393385721838668720545305077565526998655341419049673722847402978553626981308536040026148551573058552237767897456013011332564171706815998101452145724531087822004603145233516119716739875118033295649317874759095448596820732215040130646412458901707829539914429346913314203673661583554115697365310117535887441166373682866669657470041953064947172870387828992021069479108925194242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974740725743986936139279012352,2416686262338794028548527788545,195868859424670205243167234,83492639235,261155133526676654000935429,25151356598887265412911171535933960,116242878985,30830530399284500837764638585557514,3763492480676610742045980365323,22068380834827200363113491885986316,3783299521305122734856098255374,3783299521305122776637540635153,3783299521305122741453168022034,460609887939227939716796947,24015403004544226548948421135438356,2773092081588683954088936247838,25962752021863695313052498836361759,3179172683282165060019737006624,253892933046530587658666959617190629931,102821302828,696979375635865440794415236090395400507950,36749283285420354081336,3783299521305122770042350047805,2080014525801965732134944946546010033033790,3763492480381408725488492253759,167499523096797569858989167893114950219,22717170344465971189690463112794701,3763492480381300654491941311055,111947453008,86177649233,3179160593728676871368181158482,113021063765,86177518166,3763492480381408776077034000990,20852783321153248467716964439036546,374776154674522877107835524,3070166259093691429063660081797,3109852885197285618142229107491,127895220370994013727906730510039206600894300590896,257527913670278155382723391,257527470516024240295744371,6302376030178068301572861560293030185694823116539461669865,2079965361398698948907810526186,51629064439218735526484881901920572640918205944175209823376369,51629064439218735526484881901920632062037139893055080157713405,84046425123383864533722909620577980348156348666879]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4904055666072872266842670463180200624259390496198020631274084901526976894126685333409706982028785333913734228276806996651684947571273400537586443867186062291377210307511740435936709070364117668692674468763720455805354354331894882587250521873857720063228508171248175610291435939577320260342570802453130688815192217621906604994992673081928519197891961815412169542844219532630459792230958232555461101557778163504633012563120160868002728588909667745439322417476521729540528403748711859074312120821384448219885056045073515045805264313315005351689929096847039436729240978824248353674700403325129962957961516287936533783365937272566760196181741077881465027984299653048040696430469856258714610823389057468105201829221467331141167847205510339290985081200437001933965280613398916043665878983059677881121128960672332909040980803450202521950877097415786353913990299773395097801265165856062316982910423405011916985625293213434879238645617667708765803789608784014236057205447813957123644485971526760604763871527163940068435096307072552630167578958953346708879177044641114424959312616812657503079462026557208554706163081474466139612926166363401298783654364446505892870426953293326784298776223192364756326287558691574399557246986994792485568501408594705874870850116280781056655749967768241520793121528573897574770271710457191684895890801218740826319877768990046586039861553097096839346998784732112650628537471497380426817193490132289590869781830309609524283791484439176912257322644725874101516989585396291419041503650363843191814164187460351551262860398744404459220999099714531925729084178632168032879562997416316184642649619125387295122398578628955952075002016367797729653089191281783774561688814966518219763510425653295463545083081842969952364026515395616017132115471582165701223110942824038458056037011120629200514106450608550896619667777071052753322872757958902072504559415132303965977424156259223328859971086219818879824148459605927333050123121218011061868839037107409622075777976624089401075190803346934594695134680081612430757554220354883182314747543427835819046974577075809242294414245670358360207720452286241281557970103217038659120309532403792102397223708614463313408313090152120933573754299073231383284254566222971603946406287473894992932071720414333140826204883166835508592243621450965199865762482693816638954556820672395442539254622708741387245977824215751826401593635621296987761058581590291253895703387756794549697100848464548057640691479477624904058140161443697638660163223978204812852942506167352739372190024619964378062525465320867723653211485929145971381360388904942265106775111253583691215726020829504838662059154511472242756926005832839367983200621171088150955478064673037385425188353259499546468367893402799191743075228348240315293211006571782795414763846960703745779014846311623357822272336579871313869901408408146954478443440405649578726263528341362154720537504897865054234636290349236262435439557768039443252360004487843042891383187906428666708)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696982703574227483259065458010140110722219,3050424501787622185336264856818,114094019827,113020540148,110873253109,305886274800611404637607158,302259497341767517918795001,302259202175810550217938171,23041411592298500866392150830879996,109799773437,2080014525801965717620751525415156205393151,461828554846790343225611520,2416716485041508486718147040513,37339633152170875229443,3070233959825105641224507954443,696967412583903376551116235834102146798861,25151356598887265412911167240443150,29856974723800044570495402229896463,4209129124560900398920001328400,3793181271361012626553895589137,3080149569840360739476367480082,388084079850297972158829843,34831632655246777521429,3050424501049698372594478257432,111949288729,1246944813012393125806699218289617168831776,3070233959382329738058779628833,696981374102783355927101626065837685216547,374784271350003903954097445,3466348180898822679940456748328,3783299521305122770042350179625,361484464525216039005656364,70456386216624325530816945786311742765,9317956058027188911068416241286539404453251273538647954737,32470161148251430589747,99063207220,30992789678531565876407676504610101,379620269776376397172643128,37192743583977506772282,37192743713720954688829,26043881735241000870702729293337924,304674690433802035743036741,85080734054267234404707669726008055118,23909826915584906827088,37487134778853996598610,295011108088938300936131923,127895220419994674564521869248765150071068923041108,33649779844097590302038,26861378024972473800024,23909718829193849738586,696982702356688631741398027796764844823899,696981373615926245292694270235690526578012,37487062721259958670686,220050178208687569570338143,34684040540910610683233,3773371812585659403318149387618,3793203041324257920268679124323,23909772878986988361060,32321614270791040505190,37191986873674107360616,3763492480381300700669818606953,25962752079892577412450068075025770,37191554706249824998764,307094019379952799304160622,3763492480676610709047746139503,37486702611429177890161,3763492480381246595901639005554,459410703171527897864082804,295012731564574974148908408,25962752021863695313052498836493689,22717170333583424789525594193958266,85080896402675740690495679971961869692,2416724952245188739340851320190,2416724951802412891149093475711,29856974723800339790405392351401344,85080896402675740690495677771059336577,5709671416650001142840272022768066078206072194,25962752094399687247816819125556612,374785156793719442012575110,3783299521305122770040470345095,51628990822562822698014490318733878716655783541722761498236296,468280382616925646485327670351186534471050,422945697620590952027699400336875759651650136410686131802463311244,422945697620635855204718465978706634601992884676670243829655573901,422944693063633927158208963259996813064302096333898798033523742094,6302367049981257683728255562606467653481566845374070822287,51628990822562822564253581916737366243082003127786246530962832,51628990831543750616344597966963008869725160193900621218485649,3763492480381408751883483223443,32174472690159508329876,34535655966782998517141,33945288098829449794966,34535439789602838222231,27451890065298370401688,34535655962384952006041,31584104822205959607706,29517817271173190391195,31584104809011551475100,29517817253581004346781,31584104822205691008414,360275537912893099765470623,340930363327552033328272800,442485446296811935570007457,360275538129070279925765538,336094069753274360757032355,336094070185619924984599972,324003335781555780356019621,355439244482743809409619366,423142632912737698656753063,423138205676134613663028648,308303831273901293110203817,308303831273901288814712234,253902021312832249476519339,305885389230775280165754284,406213243949297436000261549,324003336069786156507731374,2971186666981249111185874326959,2773092083064675681564833224112,3109856503562975099229216085425,67796956609947007405797159546214553010,493256788495342665231177139,4278446517043463291804777190836,493257378863210619048629685,483583611051007752809289142,4278463445251997265129083442615,4278468282136083506145896502712,4248735956100614165207198209466,4129850183324784999436325655996,113023030717,4169507793586349827613654259135,4169524721794883800937960510913,105504216514,105504937411,475112864947218479671547333,475123491568991181428037063,106578023880,106578548169,106579531210,106580186571,479956833592163865285170637,479959195063670864927069647,3931849907134657444862888711633,484794307758040261008233939,484794898125908214825686485,108725245398,108725638615,108727408088,108727866841,489619974782594029768021467,489630601404366731524511197,109799380446,109799249375,109798921696,109798987233,109799183842,109799904739,51628990834535444155696078282389877586644294833874554341070308,51628990834535444155696078282389877586643114242253836929766885,51628990834535444155696078282389877586641048206917581459985894,51628990834535444155696078282389877593898144899467508742133223,51628990834535444155696078282389877586640310066833095875991016,51628990834535444155696078282389877586642228798538298871289321,51628990834535444155696078282389877586642523946443478224115178,51628990834535444155696078282389877603569551456384542139782635,51628990834535444155696078282389877586641343354822760812811756,51628990834535444155696078282389877586640310066833099366634989,422944692916514358523462273289337877358152326473551295807975888366,422944692916514358523819150553375037326489519105020364762868127215,422945697620617891156629447759736841722173811952008482169338238448,422944692916514358523462273289337877189776765095084588241080817137,422944692916514358523462273291996414548685215026021901115113903602,422945295886106826409060562269213756431523181401224007674110449139,422944692916514358523462273289337877338345285844985211409053029876,422944692916514358523462273289337877189786436501641505274478728693,30255578934535570724342,34682797512225863112183,4863988760683451898,4863953572553266685,39845795896732466615807]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 58852173320878273964492109137484378790792939823211297927406481414751883140476288144229426503657424972562507447617269667563867392994448182430541875929215643570935762922426029692562303812868439833391490356935762982939945389745419555202424914248513527042540304105351859105428721961811630096474899637812599384572199251288908016643514790140177562934634277577407517646449019483462285251439389794700333237748564267685164659169231039975549899685661302046813097849055661940827529779670721975246014442588388242242842837921269113223978321921879725275797836249971657086582809896334492457615828790496480136027628956578755389268072953891908686056116212525205484505191055554123439000112811877804856905226868214004905328739752215180937917235225996739233034335813898639133804961871605736265672504058870180998944940971695538369474660477966844338130441666888239648562201992502728287423324433508491827539086223994223552174506215910721528357985698228360124012783344546593528288790048015439179422425934975275607183134926552847471539162140795406307737553000414530180582540023297183698020454918497095950788192983187418728487569587654870772107220094079891840589508452191523443533313477122272440419809893491351883064331741436730351595673231284170872831461659539225241780079768751465592609423025169727504352181991347912423208078364619298494562722356313094520733727696480275787858918775998335285902850815188675935022571094890496581368006835211007759368865748689901009068479782474791843174414365925080141908284052930427929540422347593271514466153500148913865224035869157113897539791639159259284511950402484236161610609917713659907695421107852209227968523612939450866053532035978201155251429214662044039749566809434240553400322251074417133384050241808803514767118979788842428978717966703623406935419849026028066690436204117081701144322336984631795546448042295579379369646899877314680270034131089660378595554187721528396099763021069374085402715246552404104004503058557836327295231569967820433305553322710230502478757958760037261778234552637478964202570786876511594387336126212481123751513348410557203954564268149154289461223092520753943521853683987658422919100964527341830047773940375098646657059040816722918448427581819672308449829831236087646458813520163613825359077335250245052312234256859516811450284744091911757668804931699955948206663238887850541958969303371222196110866222158693914643506134964705970011007106410380951906966807627749138666575865709456544543637276320918870702097871675139834928020161063357742282107004374866163030325408997182318387905110466411188996424203795793956418892780155820478300242895061918764520524959479533883195289933649186926019765851391669439721741522985091770598037933731949746637510457220529562140460144170433257935197430601960014263642307515772066434444603943500700761659784946278604094194235302956756984709673928462706903646349295266029510799026897484183938473356393416888499672265084187425556941181515218997245198408040210837029417938043870015632146637121382362561941847116778298961620956281115621799476218817963853458210268369530939852584372924439687539224524831179848333662820838078810636211612165231089109620688384097996136821502352410663535604656820338004986780762905444283473025452775982354429820817532558127397777874169101814420641261611691531637181885729920274806804124183440088707966112372994018598104803552927546247535217460177788460106775217922389288163770948041522077199226176564331986485441803025957827595875868514519240967691710478941709151400060888901204389805153206960)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4863988756925355520,32470161148247404025346,423138205676125801732085251,295012731564541987458782724,37487135036140255417865,422944692695736213357576237671037454538321990587062176940941415949,170825595388028443832807280296320996882,51628990822562822564253581916737366255174655524842100835522070,422944692695796080118440044383846529369673110664756203945326843416,2525695107773648276458404779545,2416739461273719756116578145818,4576066273292424732,2476144861072528324441068770846,422944692916514353407671297523823574866228676928569980263838553631,20447046011897116604632826269275681,220051213280179667255105058,30831778316589461103425851427264037,232516303883928576793668385466843639353312747323214984631671375337387628959270,167502525477800362327216208234809529897,27451007124446385706538,28383337876456125538319893682618422747740932658194422041002126489635034668,34683139858365310703150,2347406355559875410397355841071,2416735833167915194939288753712,3070244848421623515705372251698,2416739461273719753907621893687,94230648376,63810651965122397204138449283530167868,2476164203885642158507327034941,28383337876456125096883347835308110448480984026409021388938548087505589825,422944692695736213357576226782001713068291159759074739123821778498,51629138004999777608373614880821921242669138733409255181030980,2476109802223759500195002422853,308312391481982578569745990,162184964348604984166547556927038166599,19797969280835569356268003460781640,2337456890013122228009368131147,264782796933714012697237069,295012731564508993519982158,2179001772729533281170834888271,85080896313483610685307660606423373392,696981374102783355927101626065837685741137,1904773560533719385161192005411340392001150110763684004976634429200163277647418963,28883389355890008650011861386040921,229723652998950395410486874,422945697620617891156763301231588862076161764987587842512996570716,2416730997464582686614689027678,3763492480381300674281539540579,29856974723800044570495395517994596,244588337076039802588686110220977739365,285334240449004164513961574,2337458098201018016701543388775,3109858921414632362678089487976,4040787420632753455921579234923,117291216067217618419757989511375169434893341103744,3464762924372085631006128921374189550138334570632247047877195684157057,3464767863899158797364023596991999984292300088344596781724450566739587,287759176754980183470413445,295011108088942715088803462,28383378341061105325436141030058600971029288828806074712494583037157480071,37045314008291889780361,303472260534549017392715406,307094757591989314265683600,28383337861645178010203766839422239584649962100409334049050389970303620753,3464762922563471074791406992889351545262590932312321232881663115302548,51628990834535443531209871862862282998218329847434060024288917,27451889966313866499735,34831632655242214119065,25962752096817538851017280992876187,422944692695814043435510526095986235089295584139252944395350349468,297428959638095568348845727,2179001774795568621825156585120,29518339723916216669857,20447154954256206821151155791468196,34978918342278345528998,13955308070362652726132898336478889,3109856503562993133419739551402,308303683537808117436683947,3783299521305176813237878625964,28042438110221288937134,27156489905753658496689,227305653569578170133059250,227305653569584767202825907,3464762924974785492293142441529687742402400027347981267758429299316405,25680714168521618855607,25962752079892577412441265270199993,1862070986719092325309359888059,31879811277092125316797,2476152119645536931389383808702,3763492480381156550297638573759,4090308651047897084812523443904,3464762924974908103911591913189859627012828102505533666263703221475009,276876482852898333780481730,30992789678531565876414268742538947,2129514395926921905593511450308,301058541308287839143499462,28883300220580402643788181124978375,307098446706524521676904137,307090477604956506113709771,220049882736481432115582669,2228556853214911784722152953550,273244834714925284021343951,388084079850297963568535248,37634727000958949562066,3464762926983458047615053408888697991136851317103954545395675262392024,25962752079892577412441267955046105,304676020545159103629891291,3783433726238289540885537298141,422945295935191581046443324871231702240783844729569191159341029087,27599482034482358163168,5709671416650001251754816520731342320740636386,5709671416650001301324402345093825744422082277,374785156793719442013099755,3070240004454149668973682398956,257528946742000473762338542,3763492480676610709049088317167,3763492480381408725489834432240,51629039919290081538458680300335686847305557143721784101869298,28383337861642365574375198965698117203303175242308689413682808824387639027,28383337861639955069226100882592999145151175770657994120420350852007761653,1383073708244919693518825412260563230988024,3525804365175551058874964514555,295009779797257610433042173,85080895838114635599865756829499791103,2337456890013122232409830594305,3466348180898894686956422928131,577178715886279451109385750502753301632773,3464771154907880986209942549995809030120833703154713007491904313792397,30830530401702795198851667574822799,696982703330749374669967986717291393095570,3109856504005751019983640270739,376856904817747157976014943508116702088960520434295198349153048532,417994719642552770057527837551045559793259179288408743736910321663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 755690904632031896091214728132445088231594714080039250134044794716269010849623508401046441784674407498460263783799027697561612687523155606642716777894531176383165803538661713686064345976682751727842277511265340044024227282635878431050362175910672454264120531503471080629879369948889657273964077154448294433589885647692495579284525206455241672015783366236350192416518872954891485751804303438682991388352162348265760743809173568746948691353318554655291467697435200578838443794068505673288201682181453129114651465069998062849954000625019725814403332368023081630311901955273499354669638046979888913161835007752312073289698778991651983783083341415068384153961022682740649646079882748843886592007533164778357613234525841555068575646618646292629208263221960387270478483915631088435865639522303691999104173327604286077806766499274847116062016446821216048065378835958574122883027638466335533086275381722721929477258800382537482952697176004227662580287478560881192134749883675378583778415824948122623338873706397407183154287174403916453357366077130194863764904106020542757084934639535413768031923374869243591155661621558645427460366022380916619993202232604523758958520220073496013695985594996599973148683496553703107773086159644702226471673229572760314562975916218978423475490766009879915653943708343519366992652126669453422850127852261980703630043901657334731469037250914557895226213058854141053923046925997760357252334866476349180098626890948179567363195334969276753369559162776042876686114364196059572428795134630976082033160433436209620618338705887761005950929375788911047965832644251202146659561281246990634829111223422227085980628325920207843402262936391737391499123252543197994758867201037664012580679287659368825408838867034538518561120838001639229182759728223261231960786978038642278545946215627022158637514361461460118324193609790229740777770738701017977284800098390368643471502818508534292327955891655139357253118652487938006323286910882870844559693775541398967442814715917028465278095966575858689950147844499610043353851338071008667394422956209104336165796775057069685233572295101969929752173096085625543650151270907661703511656255863925461592208466077303901604165771408260157911200932332321055222960489651874547774249918170134151593428002564282851071636800176157652341514365969966770902108344575946410425081675308147893602679719775472968588422409040056439195684002009591254210671662571190231831752048322607058822548302443197795753088393193149599606401422238855687108339863322891194863710552241276252964599196517271176668341104190243665587915646902079767180907189566189869645181818530385008237178298418802633323700932882899799247902501268198769544766440785312155809698016407070943511069543915069546652867623899299725440913664043150162906482026765486596657748892920498498687086921974968803759461417205446887184324481849457869002031454878103319612822864158391059827765643254416153963265117655677770355444395863143744386660599426331251350677307933479484687064619021801107382071416314783469623854857377818082045794318389131889023284585082381539239199838358557528417710437614261073456046671567712694205867162563238063700590289851266216310522348643474046514885285299791389888412899694268326308131282131526615741374351338989070216894610501907423924022039438362408494000878698361584993519337488699997750535423121606013504790726535835567144)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080896402679367025142574303210149910,229723357652873638582655007,6302367041941526731216553171488055735462800623097898899489,422944692695736213357576172333499773469400305165720001965647501347,3763492480381156539303864473636,3179178727911263133164805330982,2416735833167915194939288623143,3070244839271966386558696986664,28383337876456125440210247513668955364233925928990330908823475095441020970,2466271568626570575564973414443,302264220284781517201020972,327633951208138468296431661,25962752079892577412450068075026480,272040631477986096472168500,51628990831542288623971086656993698326729791453563549021149238,20852822964247396924877779189241913,2248773312146818621128288048869790425094211,285334093019179959473772614,85080490189924980418096507144166086729,213351479155266679680882796648219744336,85080896432393562272676988942349211732,3070166259093691409269766527061,374785747035484401603123286,295005647204103770776639575,36749301299813494134875,284125314881608709078587484,2337449635720280714297320446049,257528356446190115056556130,272040779520321841877620836,459410703171492704633395302,264782501767774641478080616,2268154009510857614275298367594,3464771154908175336116249664013916752934400134804995491566355748264044,3070196483124643542324197759091,24015373314535170207209913720805493,25962128094038823589387852846209212,696981373372111475047696881520967565842671,149555675508627120747522684244203805027,206050948117094091949500404585345522026,91546229103,51629113479076043413334310957270357246363418232491735101249933,27894846130026611874192,3644650234838800546445638769042,6302367045231377476737696363879832599203190642937412491668,308312391481989175639513493,253908023169185270478725872963636599191,186096463075730926634090414880080927128,276871759855834540557343129,253907698650631610280138872415893887388,33797822254624552360352,276871759909884328860096929,295005647150023189973277091,2931567749578026543114636859813,37634727000954654071210,25962752021863400093087526422354348,362693684952237913229597102,304676020346983128644852144,307093871986212386994330034,227305210955804592599898548,37191897052389272590774,22717170333583424771511195684870584,247857539806734889492552122,555392667169343382335576779598782557100476,37192960029470452226496,30698553024673011177923,26861720371111921392068,3549205980934085061,51629039919290081538458680300335686847303638610280524270574022,3927605124642085319,51652612997558112590280,422944693088189779522933155890229482451943727461385801953392761289,33649959941898096777674,35126834603619243170251,37340461887071689808332,422944692695736213357576172333499043253136972134169528868636236237,27156868263103848159694,459410703171512495842433487,264782501767774642820323792,272041074776381591135361489,272040041236183747312163282,243019918301084286475344344,2951402603913293970901254085081,3525804362961725590651708676570,2486073775323033812326495164891,3525793483957514632296224037340,3464762922563471074791406992976473136439378611907382036550218748828125,2971128636475674098945734384094,3464762924773918239756482619471416580019496876275052138573961895385567,1267792054142494204109090363874,8600633083084024112648552952437219,20852614966144051530118307363592676,7789386226204146541703005213366757,28383337861645579450463716946249201124164381929852118434528405577341901286,85080896363065285472934564519535352295,57163132643667681455728475384666266088,70456386216586847059251190246918003177,85080733846238899944036504130804292082,696981374102783355927101626057038639700467,555392668548685893131951695983097139042804,15612209517943605191394862202922440310777485813,15612209523925131172426983630989572082039036406,14317775398827192630992840816747663542198671863,1053637458062697760418277394244034501544837821656930811,1137445807864647083870656279453923267145172274601892348,276871612173769171545463293,232516303762597295849084126811589145681682525737274029714453209331750233479678,1802659536682672835917214587391]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 147996748150822864066050480428649204307496304912010097054875343217437214356438300134211633595179690912268656114855256144347787549246500542889464932435089166897672159859218052123293930090584493788238715302196276344336039158882515103139593998194260130950901000610067251735284261234812357452567753332960048261150291317678324732870503061220905157470306517304948773084116398576864463308486070654602065571916119818751621152209488249425083778656134250640329053757622183574848973000130266403141971031989041094470097977043399185043513460834437160377297863922270117501520399546859969672147155117711475570033848607830404205698060329637383779164212219516645231625860544755337800353107051076202737840070078847304338927139059649683424037045623347048241769685145910124094534509947686639815928810091028013535204517137268891705050974878023816831611481456187977084126402078833528157829947159531730676572458894762810837406276146427983920505790916488000540232848063857577985904403422962904741574926607640440873969546339549145199930801864790969563377056604899255290165456028516545834352785359162160321234586120427676022283749298688911615751179013433100040312216820603164476608606661512199950843021715102941520203229852204858786913890585484720788657593400512158612363287715080131187685271715783844084944314191162247504727806063360250402071093130614664383807036361694186748818698971744076546990768646232912423362062263443577963324182480532956536813590420820600484078290061704912640696188036091172570508325477827882192392259210055417140502623456558931987543928882829572317069798006066326871990057437754150671260853341430766005296555404010484314954643303840476642514412425502419514442250084437475674753542417234639465998750781243119177991956231693661436867670524588472852492652249138636665780412911085798356636096515738258991546330202157124543294833529545287316734595958434682604691850708915064235301486194400725959306129614675006068230878185369925647915945616774400033854073293696979134646639139442992065654121296621882944626420607766640486020082804263877622806445333401117646673718852015539637256241699193768170759380482618375358684382582869467858578754440818370274430784014347165649446547161243604512123982568616153295433212477277091242620801288755296222712233745105476780985879061892575632093669533598909198332784760281041125054918208484359585974081583500169541439350115336709570031030085736721584941254436528784449314346434936899709688984157292783237406998028027712006721943234159207646567042640518732072657724659312062449798760093753889335122983700458450665786180546100990562296513561148752042111968346922453622941271478894332885271234818193216445966506069283811938294814650949957204349716335000766240806840044570999217074117331432445086503001748609608054807888010059087814641324344561501336694778229108276705436266966285776152430400898401158097151985310520596669195329620023032924067874817027538416231445777569762419679105497956259388645943135540800724888226642224074415235210705064913764658811975348317006284786378532414593386118366486391553059212635652958671059622220597158660447147595560934985690670786756918856181237244243160107244719642663185337980600676437629373469830302027681210567427949381213517129199500808426464379551403481676069755239628554412686553991588697219007787522039189857237475312)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [226095842306254599969643009,2268132247813176961412035648002,2337514925536680037839022496261,2228535088418015971499210840583,3464762926380929840802432116599222206550633726860030312550528923769356,3783299521305122785448399149594,2416735833167915199338140572187,6302367041941526731216553739395491995531580956384511171116,769331914299502774806708012132065672446818539382544944,3464762922563471074791406992960138253112399951465224715453021650459186,374791651651070986844609078,696982703574187846202461666431055875578580,5709682305685905030615137425024102322459286229,15603905024176264896146468707109512411974113567097694275489219580751523915920477297370,3464762922563471083770873052721197807025556047658196624495947882961678,281713808976379604833344272,15416364608281867225941056737024786,127827189817212592623305467004136162847649418406493603504269279140646063984392914743892757,28383337861643169043403312944620720184092511021017424190182376546170608427,422944692867474494638461200391899939568875824663608604674867108654,1904773560423008327969428724270402108386221478821885344733600348406099722385005370,8578337496947326093285507405253140662081409781325621155425798020528732358720127664234350505139013,127827189817212592623238065490758427287109452410980262778438752888547914456671229360511815,3109858921414614328486222699336,37191987108970669972298,422944692867474494638461189502197636949993533605389680569964862286,28383337861644374443101925651915561279341312190871202169549948047729138512,70273907746763372695256464580543772759584634547181639560609656362626759825705980716724411906112297820,10036348133989489350237345797988909972524538722,149555107502112133697378280161702845289,127827554245535389104724402868932063855331984801658738023918475672041080009424320056302445,28383337876456125489202208489272770118818903251300210723751815839424486260,3109858921414632362678088964986,8578337499931447607310098575478960345323105314141526468166606809454649870050812829144629514640327,1904773561196287024578451797993724403732068772060616127610895773938008846901746640,1425324181369125306051287225450917686757065705370995314686132720502793661007043561430742646332161807643365023568592165281218669255679]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 60384131079885602536994029214595671890716839426670359751601389033863464526920448079396304816539887290197861864599921072269259807955013718109306031555246882860431952984909451060325116585993644339597820107949239020693741355177990434039742437398271848419980363379534044408847289948535351359962584181714451913827909023596209954642891815787599554804970403932559153751325055138975894784584064130538982432402259563886613315204428377837683635673404966653981893013441039623748146936268975663874592270121628517133738530763402666859159021543608509604580746914730804881584683435587261071860986834151865007951634662414711493889629182033056179517625607654182459703807483178295972350256869598176483644963275118553160145221622248525199685254228958078188052223563431420411299711105589263251423984347876633505164885489043349687900822966494889018582400076930104138204475218853412570228648973260428481664783104083165763521000467494650047533020973631101482519754510138879511483518897802482011276100674368727919306154713126436809058866136394226595279138850587086657595323819039962590165524274219949388958971148849935080674784971737954443825466250199623827842471665277785054468295539486053335189762956836476885515195770856746352907160834017044926781511525471792840991852353911996307776229673183980494677001953910023145086488476727417613121728739240520703258261433928692566298345058072970186582689721802676418155347123823463603695832583747405283706261460645794521965151906547465457138684931020901266337877160701408930372171360169859721787142714550558846972870463896218616245850134214164649296915811646051375229419151005502167137404524241227466358902178020864602255935329056230925733207078240193170859423925328459007200307009423447690200138665629135355658310991423577837150322510260152316905732475987378615742645220902777213765347822149403566347095197563044003506778373491491866902119949138802642210499444683986154378606947467653206791034574205852682883391270823472784122831266808196623653243443171250957559716021089414771925027168316690530057398358134823240663545861691384986311968219079366452923569630589026610846766854629256022273090965399776989503110710732079379420196717036992841840755459428098210487660010107231538902873793407698756922264260314482238692308933954619881932154829590374899383713003065504771858937684069697642164329972187410878690052110244713248375894782154438325759894488927061345471386590495813202834211323358129765121399617806882145354695264481162752482152560667790441642660310850881961491152106830685947293336768362772420934811179107815384633508450431405504779624766048982734770958139933463705557628841647897143504667617504763137710193402542485037638672632541856769777858719418026406403133732992271588026851296420300757055015306128384727075965155012275179374762813109172701553898963629267344910638661286430781647469320255055237024358917589244049787111503975200272308250056221223231975332967315997802976107832532482536560665086360457850916576)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [307094018911444295491034202,461847149182795861154798711,24340129601038615233457584094715001,696982703574088819461061451322748981091450,696982703574088819461061451322750323268731,51628990828549132646296531921654984979247257520189169990933631,2416730997464690779602815687808,422944692695736216280624151943505591677915857234136137172742053089,2139382856949714265776266059001,696982698705854903083654755735878830333226,70456791864816395907587973963235597620,3070244840157428127491186433406,696981373615975814878518632712514185764223,1904778086202047837240090564582664403848134574760219330948393441144382732010003967]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 24701217909675517324661142979402373946740657586236830921681900268488522035549208525851932392307929880771846127197418119309186467790954012567309670034557390816863443658874713166460979728992298496010238717905530905810215537386239165868393515629750020178004120852286936265400877628733437597947075060884414845182731418393906872024290435082955012958820966533579168287646521655779170110563927760595190734936128763266094880060745052506449267607415725646986776365172026912461244541607790532551721152566031145324775843923186381883295597352832532042775134503195173722150227735952134934612285600599563786448102794182605472648536999024736747517241110246158879104976127226066985704520867364496437573546784032618525373803335503065590110063974641658237274966243249401414900171003702020841320888779738927572552921159486286930117557265066534249759113720653464145833645995126561050612199550937316864876508518357660044615851280079611068302357820384718072070571575461723188950271303096362545818617657559363211683665602070824885453792906588801534493023937312784743842206102256848823443183030247018554344676259830828587176192442620374025651134944771064150223033331399467708818609791278549636658848006262740913258536380036027703845772280648862921780546499183440530453444188124292800057342434137419805429037884708247868586140779935822761187862693868132585786073628010249314582805724210660551583807376210123673959243428635605601663347608365619228872651611482392040948037336215920275500430765211154080975919208606747576832459611466837983772273654268307575463944455239440998550330775781547415286886342528687848290886522299366701213998684777218583906857281236553869694072225223890517864033466174610782033474592649340288452621726501096480003712106413913284693370682842450962310782983592353647054682719196831388432709155761654810159439221842810568326700261210401475989573004435734804402438242984727069765547240641128042759680785196002855745806724817293737197450044360083500356287746259466689603325229651322004264205275345773902918942439502483909852649680735321680069452529596812505026200597659691224748612113848456485975237435224860086913692518169143941100514713720538906315311278102623525283483601342010633901324381618088797411964837133386504138951659192290970247389505314972060228682819562940046657539664991902780526083931827052084559292668280291433981467685943375075890866069377343559785982246720327015814519535325940547110300166776479284168427254265904766352249424440927393498865493082068026150991956271124407663617345341985032724239780975204465055797827457896814271738575609911187591163343362192310232040977675113352484241586649617684159607681385340180582478602237121838055222515053872830056822104491847882543474852578526713983664801670836364352911778923583619086758143445122169506077312343696929090974417938542765543117408716973802784088979540369910862706750728205368917703307382542234316622551076)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51628990807584986982126006239448423250702108637654376438832645,307094610036051128199585288,220049883060762597666364937,29517817299764519411210,272040926085408733606452747,430393531643407235837730344,224881455133263923552755242,3464762924372085625019818259468301593182572765320181174647476830117420,3070233967941727076852239113773,374785747035486605189783087,295010370147117765495496240,461828554846755158048349746,691528875508913310793031386910261880495670,2525695107773648283055474548279,10385851611655196043942966307626552,3783299521305050719057461845562,10142324031407546594694035724639813,308308849382854663074553414,30830530399283172329801207826521671,3763492480381246611295070232136,379621450331966117467987529,276871169560024181851692618,302259054493771569484635724,25962752096817538851017276697386573,3464762924372085583115643313943876378118045374566407392835778832014929,32322569069099636366931,422944692695736215184497923942670190422509734619923623864901606997,3179184780067605682460779093590,28383337869874106573335434577611483507017131047943432203048284414236991093,6302382016488774727276800240224529799180455141943746535031,307100807313368986607197816,22433835009961551175290,307094019776269566512963199,6302379023333421473590946910424893414843310851313750023817,232516303776088792133934570973064012695452894380332520138749211851333764947594,20203696714369596246749858442813069,4232920628522029533862181771214393995498980566285186048690255703514776,696967412583903371714232239643079863738012,114741705684016548300411384215042643276104031051427,116070898748993955215154853,150905753736704127701821282953430936052896224911020,2416716485041508486718147174066,2832519253416520878227651763892,5709671387402847277358333035455413774404755127,210650096470336542270531732825461177694904248393563250946416090817,696982703574168062137769316963768482569922,85080734143406172115689785660422921925,85080896432393562271902303833058975432,227305653569578170133159625,494463942418609938515959498,33650122190237037895372,10385851605610567035968202602880718,28383337861639954922088560890598756596186634286234562956716671385096691408,33507808469383043726390169877913300,2030447760270347919835995938610,10385851615281973502786853831745331,3842681952546502449131768651572,94229995317,146232605647891251157237260398805655351,257528946850100063522168680,295005499630151179220688745,93912587194763522315271974137214795598967085571947,960924869497258125680076081593414204975698524521301895841090956857061399269551402820162022248869584379768,12132890419179621167658016521044547903598894969,85075865770817532749033080858889461627,422944692990086119664690239441883423542024720113361232850159181692,461828554846766162560098176,2179001772729515266772325408641,17039707665120274088873382851348301961787219842,2337458099824367543776212197251,51629064439222024708153601245061556396961043675497879458586501,224886916450593578097123207,17850382531872038398223483368841098,696982702600533162111968560114199327711119,422944692695736213357576232228513425886132557658160190298170630033,220051213172135061398167443,253902021709162212166836116,3070244840157428127488770416533,307093872184388361979371415,383170292933779820497694561782765244086701916571967403,1306841153458658967574555208856757248892846,29856974723800339592247008747102128,691528879971449522330355999681588249730994,3644650234838854613822638235572,232516303762554510721749490815784389511615608921366599140780817461473152475061,3109815400085126236027799642041,46773717399143044332078296709919941144360583569338,285341177433676756256202683,45749042318667342389181,29856974723799454220597860818657215,1047160338982605551532449903629774613979532368156355726891084380632120379631699030805647138783,3783299521305122741461758975971,85080896402679366139698865363563618276,2466271568626570575566047322085,183032922590828132729933224173240015469760024546773414015387684625495961498166776250540006,295010370147117773816504296,473917517606792294112370665,3109849250008075445639591141355,117291216078102665422525656852680589960493959258092,284124281611710407660216302,78429725772089539681106878219762540528,232516303762554510721749490815784389489851496928808033528372103528640342532081,659898956476611207891124768199771433504621067830056203331494354930,666480974705896032059744644930000835524552011292590522784888791027,671417488377859650186209552477672887039549792080011900158846738420,651671433690005177680349922286984680979756961692408941798663430133,659898956476611207891124768199771433504670641020576841115406475254,666480974705896032059744644930000835524601584483111160568800911351,640152901788756735385265138009083227444877810632973882755223166968,646734920018041559553885014739312629464808754095508202208617603065,673062992935180856228364521660230237544482954755124842238283227130,653316938247326383722504891469542031484690124367521883878099918843,671417488377859650186209552477672887158400501136266985337397747708,232516303762554510721749490815784389511632226867779279103031018187190840729597,28383337861639954922088560890598680347013414745876157226459766998710755326,232516303762554510721749490815784389511640203209408700497892879782337308729343]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 991168936749549484219834650444459378256955298272950619205616991475519367056189968127235911721150984432138029242789723605407366180944258562570920457488723241488520483707892642888410124498105934791555803410229259458596960710778664080701055310151636110661252061839628321082648507459109113883532744269770894492186184123785617603781225262665977562656987919872440153763886175499299768748875394598130570667887667226702740638840430352853785030397761880041547744782052811447755664496484615753672456623969852279274103586973529507076329487226525879635523540381286681628124131741128226931814902920401401331698395790790479610938277921030058309050711171965556006290385765390907556388406039675914773729821941380065442248073099213489335194731160266191636338543899781688697124749387161995961042537619562238615747895970646956170197697699088251094152718755535401013681333329167951721875701088056946260621340426464033271814077030817516515888825904178579353306941362649255808775709586265448190979386057546961722374622561517931849400533811694907453257576747705397399375449674910846014274393637502398202514003801923941013050934271275690456873972614328412682831261120374845561511459732387063524962929406220680360774486363895185074558008415356417154924674781405115985956825768641496344074713822679253520327987675284141014282167555348504099829731375776229468449913691496809994150893509799953833599322030278815071455485770685624833994033479710361538657539973821776096438104863613358569936196083379454301951649337854396580550889772015194253859444070226437944806001588750985651672581546174085156759714467806530281243619292712790447961888289805093435896684605841938903994415909606496142607676629647023234987289289629634699461612726146483264445114793779323806700764623434353796535321415011232488610979735029071647318722476813766423959729382450163979929631930685072025368045955556242968265425029464043126967860289956918763547681155331580631590248659631234700806235802123818767689225470189431618827753734014494378974609599609582781849474795246728485918314909755957346719128518454121702231528882071678493155679950374862735519625727892053771942750812902429235784752523923861701319214137110020962574471671909352616224546209355165682758467294361406022928565890132989060410683074053516499474325643886906770134818650683005192768718876221190491542299272837137882416136075651306468105675033848440287133241167437856963018640690184057753598750447456767349940735088007941120718100615394811516752141085529716960101203601627122550579970423335367771690603901499722232290943852617329352926661801562567913505659833951238905750550408694401123137818309105568338610981636061611539418499045319200236148604863518679663156454354490683948905305558539327169160560059135542995406243274034326271106505868846482136015724062197999631065430776499703419258188558016635422081941373075698853202021390641270232563222032332964294958449287148468529288532783423050683693357399950034555803976629570875098477666077800320595255523125581577055825694384481284740524373841656576244534960867069269182739370667186050347541644661897204477551683300168144168650789307247941755875917183017996438802303522152542144937308199928924698259075045875060091516982084481872312021108895306585082374742861747618501990941020588012007395985094757066811472040141272708966785886109244595519364199784856908720470117897470107193136)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [232516303762554510721749490815784389489846179529977726645782310771369365872640,232516303762554510721749490815784389489846178961971205614398072086330486333441,232516303762554510721749490815784389402733893598217479999158411268835361726467,28383337861639954922088560890598680347013414676539423702210929473798578180,295009779797226828402892807,2337449635572706761707644035080,56377825827973983313929,14318896375555666173697651648423287346596993871350614664570852471085921524318230424104572868042763,28383337876456124802614272069301998867758581057236868304860256478601682956,5709682299703242670097402973287401824896294927,295005647258153567938289680,25962752060549764244564007510253586,232516303762554510721749490815784389489851496928738679870919271684432283770900,24015492194255642137883793501069333,1481088315787727312504174319048944838254619,31732093114755835895838,422944692695736213357576243113561483339076316159645947181205561379,26861305789239030292516,1197918893760694118541687762760823757021224,696981374102753636903678039636835883294763,85080734054256348316190362540132573229,20690553698058232208897043009970228,374784271350003903954624565,696981374102545643634264981916586035650614,19797474050411551790983690829242428,696981374102753636903678039636835883819069,222469064811362123680358462,422944693161713635561351763722019237968399822393130954003068526660,85080733578840224238141605506566135880,308312833789489383155114062,3179184781838457049551477841999,696967412583883564674636817351792330416212,3763492480381408787072150282325,22717170333583424789534391629160534,3763492480381246578311063052376,257527913670236370182447193,653316938247326383722504891469542031484690127024159325844471423075,29856974723799454256633254908502116,232516303762554512328712126851581857839833607121041717080198244884259217383529,304671740017608549830271082,1604554069186609381551642026091,28383337861639955044691206086329463460526526145197613790469138898163638380,1263090132517198586078176127827441141323343455746846860962675280808223671031327713491996680304,20447135084344351220640016974553209,29856974740727514964432610873614458,1904773560422846551832571828762905718700819898056468116393148121087506004941414523,473913090099949039000690812,467946024609918776037585906512648583256029503986179450700380873650425874063347720427063191738694732259802050942869633,2773165826211092256276739268740,10385851600766894692003453246677126,15603905006983958952612428421225765560177257694129026632349352660619887556930439520496,162180745131974369380677215600582238509,3464762925577558898381340567725276915401805602477239366020671741403452,275657519914511885409755453,304676167740719142908240191,168826154864908128775745931917418996033,15603905006983958952612428421225765555791191659191694410300328911547801652223816180087,15603905006983958952612428421225765560177257819361577884636027825838943960837247934871,301049243086313020036260258,232516856225854024810744078153628992533154208712414326315145193767950116757930,3424323004772039708707489452723184360954386433340631389553261471375805,70273907746768346595464858148925245612793216773761732005541643134724915418879117538236361177537225193,4715990917635413775958785439619404543221151364980658503446335362207388866708997457559720858985961430076137983]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3225351057652371438446629461897154756841367603071407059830317230947073644028859876718372182007212234064193927849422181076782630018698022415990063092999602724217701908916952669079325290702812342830206746969639165030432568424700937117886030285539274698323574133757027128550851553904239512931760663508710093068049990510400892612075573610986437220280454245255134535406551993024619026943374594860847168051218470182288209701796474575771868592509498689146391320829103009387558884601538579874862471675759967388618990683072388169242041327169493989898930949064712943507924853833559675643733927771651186257463803011925194877391995326448618719447657433041726383081844977579970469437577587008067902252371910245648699257477895403991685791035460120000220068801415441830473763393147430095485099495043900197828224166284274776846506433737687800771655571722506017286860153231634653791042726040288343162590349431638377998855625516426907478763587915003725358836573452140934446448007986015099729344484263727797217482259462767222857971942988125522668000050031589495472616811741745767084990289149001944965400704032091638823768697268186570974401165016628801657317055203993941407912216687802332860082856618892084673684008368739412549013799626213245885877528721257369048396775210722003437213095686074981985045584833288950995560939750707919464800121368949729415935006770632611705668115636841293266070084546419360854611225299677428882642475818774813066476374294781510129338574052344282119674811805330973215411191291217403246464685351565983443864029786813634773004227859005511482016702093737662507333353157350797420650645214137434757836860959441471708228233917692638131040469311734019462405214216968890224796603244966081152762868367878382274126945141477200635546770369481109148472087244476896247303218928298024029845042646713843400278682174234359466024121239753580309590875917875121901117845554611006914690547399349543093873158845931883042460582254266979159260731640809790717158951098514350623654599566511524646859959583848925896062182648429458846694309097468419774906240239471534325294398229447633021445535910088917972450496932949448444576611804109099702615795652560247249429147296729268246087539829786185537519278018395987855994636095400894538643599478862055141432535823658934924559273361727285999893466362228267972635762955090113166756081030799558322350133506232693693574630761982846674482034445111720783225605441810437875475779870433711999361417601828404936517829452689425758761621587573498157994818909973763764374276970690943253098064590131749349477614806060437948637609284971372675119614145779349673075257306216323241055745343188328711410465554112628107623462768292923022990048852575810536260676165436225950531369884071028727928326614495223375584119893607198064728092784902559315930035197831024707430673473355762720788560361922059553950376898101011461606826783408119904228751033785434468521359458108496288369893380718538304508287200775393306160487418871161328642219894717399251820902611950581565306196541666986623207780670899467741399608934578595819585668864926086515178964961790645555748593315981332137273298)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [304676167236186240122659343,1904778086202047837239287071019653436855554822277596056740305473386491038852751946,15603905006983958952612428421225765555791191659191694410300328911547909745215164064331,232516856225835917631748910036944164087989320245859032392538319491033537487478,51628990852498395716865965243060532952128699572226622582203110,85080896432389933723555995882995458799,232516303803048734381564197412105657442955123704597524108927350887012317143793,301055737187011458352423666,4107749086650344182,422944692695736213357576188670376617923194133079209275502808572663,37487135018548069376761,307094609675629017053274875,116986263029307291246060154489382937344,22716853391916786698027702912459521,256317953139404413196346114,72450228210301701258760147431847207684,6302367045962128137505483350478422304960213860190881358602,459147400483424070748218527927774671896776865413280097786876175115,37635303532075701674766,51628990834535444289576772723763906651673219790208722045018895,2248670961509706490331322045985120718824213,31436512846421143692054,6302367045962128137505483350478422304960213860190881358616,51629113479076042565851547569542109278084828211244961556112153,6302367045962128137505483350478422304960213860190881358619,6302367045231377476737696363879815669961999355434312704796,31436620998791220077341,34831578539479455081246,247857392611126455057883935,301054999191141112865399584,285334092911086967051559713,3464762922564157647761318599117951137634480565542285759209487054709538,3464762924372085631006128965975679946063736194457472101916843443528483,10385831793732464394066206095876900,2228549596708515042955090207525,10385802025136883935279261779665702,85080896432389934166926411584543105831,85080734083981422714662919032020443944,10385831768339709429784969992774441,28383337861639954922088560890598680341696015915569272570505526499988349738,9573941134288273868821874663760683,28383337861639954922088560890598680357647887808683920882680575156791059244,10385831735697826784416854743261997,85080896432375420562882314982115386158,85080895838114635157125884663571358511,85080896432375420562882314983457563440,28383337861639954922088560890598745699172441439825610428538883272933057330,257528356446190115056689971,85080896313541645765621162123046724404,33797804233626825138999,10385851615282417269506126032315193,10304583244158525925768669290603325,10385623761771669292130675460711231,28383337861639954922088560890598680357647238642818750685351313964836102977,2248670961509706489121953486469736703075139,3138931043004044030167635030884277595882137088229775287111,2466237717670549623838492697417,295005499630151183516181322,2694010198065413158121395987275,3464762922563471059825264494415983978863470688087295113521805909074769,51628990807584986982126004910707225117825303844618277783642968,3783299521305032704646066971488,85080896402679373814427116549086618467,2466273990020326973540907393892,303466651949645713753875301,189996297818205494476577102911879742520693182769611088553125665268337104550058824011916137,26861197702846362198978,696981374102704119302106624425839918326725,2476177510334555939558418129863,29856974723800044444341829394277320,1862080658273259230326254085065,165504139649903510538813032191514420190,51628990807584986982126004910220427445234054078540855991641059,28383337876456125440198270507661858305120519622471733767260170136988197861,422944692916514353407671297523823575004885215178598164006941533158,286548627387671304760992743,422944693063633927158208946926443200859255850091917641308649595880,85080734004733911041550745019358290923,232516303762554510721749490815784389511640203777355793153541318588029953319916,2060145022143683495989250401262,1290475697887707927007416873461332492231664,7798838331625906781539046993527240496051332304726262169203309108245052827176073407019116363499598050487477247]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19366513947288631660265478832024190799660174504028559592143512758952217898538940190201457079152415613777081194205134767006777094502408860866885936743884750154261864424194978017486124021345250283835649900297369581244024707957049340224399297135991017644543496002964733195955958688333900548041616540476271970422821143036514388698130911759660677280368701701735175446231970140678025346235584414854611579451992736157614393509147716083375752326611433540609032774584705874877341038649602394131708775552415148867672032475479358738595427426760230146575422516989014409281014264987623427743460322183846284972975508261706191567536015278677979929394804968019748837272879169125413888971874603449461696405835036694303660139517893569828125735160575584174829745167969446883772283584255514724519210538622533642726497567619645102497839327432797216131418659148493410269864078865265900058468787013447795838082781079017675572989632527277415960316295463189834239201864215549411692977641814017402137960834988611237202481514174144604483863056569201417422715949082362182298948951050021945267561591344059147455174333822287126737937156930197457362558191392406681093124567434757658312037345369507783418566750660389949397954044685982297794481968310749857792904597247503773731301313026402565297742921238399963516852885022069219986174087917171171740318550355923684365915896432856509265081487624062892367860569521709908642103019222069548991358838465559803562368412514545254507114830588955809171628603958665671341407199660239872474334272194971477801380354422991602627898487701667359680269504780749625189892578142312672424021552402658498275564995339491743432315266673111230701210929438342164807715653407289175603862895069087001332315832826589552908711082758236925058612656249943812871255283134918657905152550491821428057097683980706074885318517245642195997675043745312859272495117382232295980491403061383521911946411653392223178067658547766588623819421097103547204280190553201714234992760780390155393142608387704643952458556613406327786074767962819919476511282703961758500725746106926456288350663087638363309687313125756967301031433723340419249183779647399857751126163457915601692671078793247438739641621739703308462976863680447269216628294103499042519925092837183632084426456884379500987172660214402702340792033909103747555537216063861840151203657674574552892074309137019099645092475089209164683240584330929813293548345478576724423607333656584651135318767972072838017967209255558921418073601087191547507820387116027218880618684083579455971028995301638359492839344002678446606115230442471528359930036010739512986943808288689213210178702432629406067482711982287268325065761296200454642994909860440523163423327508214669741633124866610649416299499826673505290468320699814159622757457246132641164795752828802519051900323147522551688700321712231414271891915212322906507710349766507171714873016909724546210374619348578998256870988709862924987913735237769081513258569655921888935709363193053260504161002971122019223822309633887827081887825654092890620355099633134708214180752063070879919715121978493508741372246569952326862202498405862736156153419834082101321453830176)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28383337876456125096883350758623682668646408304120819682516467377497220182,10385831787687245000189298854503584,3109852884902137712962876286132,25962128096456822802554303682225334,3464762922563471059825263780590668528833877951054620390774310641640702,212697088096018671608212570949981578495,85080895838114635157125884663303546113,10385851600766451952113692179735831,13874435973048226756009230633051416,769331914299502774806708170625871828872446452474094908,295011107998866309462500669,3464762923970449214629446642258408770299790302740034962335164188108095,232516303762600586858198754257530600247636636006049783782478485707157566432576,276871759909884330202277185,220049883060769193393956185,10385851615281973592885236000531802,336095397918854265183118689,295005647204103772118820194,295005499630151179220854126,220049884628039459394692463,295005499630151179220657522,3464762923970351098989293745908403599446564294178154268787252688889211,253903155925727317498930467992174470529,15416493386689754300513593473181060,275661947133089575702144445,2129514395926921918788456293823,1904773560422846551832571828762905718165602020603298612474140748097768343327614401,24340010752750362510993420037793219,224882634860178119077438916,2080014525801965721247528984259043729515974,3783299521305122776650426033609,24339961177118580614634365438305738,769331914299502774806708031974165297355679771900814796,274495966981185901733040030688575137234,422944692695736213357576172333499043282845114634813294311958390227,20447154954256502023191889649477077,1383031172137163905882826822793440141944279,46773717306586240691852218624334817233959721379300,232516303762554510721749490815784969369132972924969205922034482950001766213093,301058836564314606005331430,232516304018743124692928135002173747730325074165499237415231893285293773858282,15603905006983958952612428823671357549773238490703981114548388414804407900876766455295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 69250832252849765611665353210855114577572868275959709866135231716999871542055738042215737909537320870769155036941242754475401286489941842550529670184107377344973086282078554189240833627554063096456209767288650459473088471216205754942156662040649574210511227773738177406762063848412203774780177960489218282354164560710539714449376185482371641523582178567586680436372126722903718333750162442072988697547440456585185150153014735306434199801688904496617011007365536998169686212860918289350546267912408218530960526436515417727027077121818657650768905372415826118857550935266436322653336307052351844310328188974403529767467773293979429736373480157778714107589857613086674513336530529218465190572504540585356749460033089864639150815801781633001437853129291966521117119886575713636756760469750057169704725301144351927843024573652150376730165010015348158716538304742436517357062171490439173379279821949633144241742721403920721022965775963228431512583567990638152733622965601563344245054425423065844941110217421207239283621553681766164492461667699730717570839202132594655329784362870512842525690954568407839686480930079648612028009693671894686542638029177628965138439501777259378073096862500125721078293321757056038186809645735181717065146566738899942152584937068834855217442448094967441106604172580202224531220895297552798198645004281908850163690900781838243739287358482288733528807518693528285630219548957114309632853909576013286783333699824486846714371161895796551687825953138552841752156907020600766780360702283603511154320526204767788819475202120694370042727504234732386247876383018271323138013989958063745250485172396318946582410528872747594800554791381433283032503666981148371088806644918882512154398703534735645654409404433522124447667241050689934279379437353990710061531145297842813357647379509136266199984235956012151972424539134795617070345609109915367063101450142841235897689021195393879930000764577033442765284719198792720912132721067456897526091130496012118334099653662588741728108934315221173594812657474918859950899502171707047592702900045614764339683292879787853038681836011987213880273349189280302984381362200475480269134821838300543216537111277271328331944084016601751690729602657812273955297801260068769383834609062113666889804305402637545410479772077726138096127131469353982610098901766264580680309923381292022546440821554731803528761224025444822110608575706241322418863190737027835379778050465716822689374468694747506740818997697459029064385557596023418469209111111931969236403191285906641276185618005586620354974672647976649033096595795728100413070000195983913080947606264824900539286724182756871556818413425095388001879668453601353939568387649418369573815723234583343788107292389281379883004501080193684654343012330148394701795872831318327267068624140561494338295097325085977339325025202035571191499968095822320449403731227300120704538199832214111327863024762886792743115033343911511900771963180122832553602751782634661744467479882404069494983285332711703709)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1328619227943772030292357298115928788182529,696982703573979861395529346022009296397875,3464762922563471071798251639619327485616457589643015462909222600353340,422944692695736213357576155999945998826788466722388863306008143426,24340010744287881575528233358894660,3763492480381246631096749008453,51628990807584987205138906731607471072407458997006932307650121,25475944480814817207829395441788492,232516303776088791933337058604779249432443321732598489862840963759375476106829,276877220794718876200478286,114733454310287781233566183637665365503833002550865,379619974628471217819821650,388082455365773622042764883,2476164204180808097878546818644,19797969280834093634738913020618325,1017791214227927064858658581561290757905919002899261018,3525789855851890149130914539100,92966734140774952290509498482109443123046871232333415388509866487065730647659131272589955356187305570,29856974723799454148540266781779556,3179143669062061910571241383527,2971186667128732985183248459369,18256278320419099347183525222590059,36749283285416058595039,422944692695796080118440044390492669368399892740088827974572615429,37634745028551598253911,422944692695796080118663057292978589349596078350334881476432406508,227305653569562776970373101,15254224195458713541794656292775918,1904778086202088331467165343258777916891025472729448689060394444636035434742589435,232516304018728311937226902190841117176470361200038046834864030599230281525246,2228550807700442060230402746367]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 76788113916118842879292175733973772820051133475535299016008925375519786519363622602957510462360537380017359536266785503647243532370591597950838098296417067569020662267436764509358388509957879977227092723886192247374940311144212967304981700824213353133071232347771833260358004043237724973301043746941126227787402234355351481914234690039045217709051706392945048462207102020441680770166589607767638673169140007386880614854221303988944858143757178445374647073861590913617741209732763048913163110279695064084388182605606092655280715677333572923954657401078560929218248713283204804091457724106735576968917591555632367207217514265598528327147723979402872097148753012888330275103831861708548856021817118593938739711329675128037145913386136712295694749066295360705809537461742708033112604851167514475619841884277414424865062660834566776147334351109702779881085466253309401470158507329382826765490257687028095855354541286844746465624473876873718272723995303264318583739987087574909872718914986856869280735133990655729368376180268303565505097634708882409808815242262336268485915468916510526000869649419958727278355157699354939487127714889961340988006239876338485902030397484224142183725448345381918436811026702873655048421882874499140466484206753477400209622174441682304039033017975426036563454967831950832621501296477025379710525111425582912772045184681518708141001463733659321450666065085262896792684000986094029730864352738302772396517725760218177343590911385164022456220429339362260381402026299991934649608236780128346755857376277578519192068671415646930567080076368415777177182555301926362522939705263016046981237557091528529590139702963429139818036488736274149224580639006906520501963609990373767304274598372905585807043831376763254143584176564885233267412142727457185216394467133407302414759359267600527668896394190782246613064560095036106829320885412540851961619891926564037969796469589625276584602228495348277995046561143166395804264301774152079989178893999004586006693454735952333260132284889163338451208349562472180545909924919109691210264533196065176065328922685243959335116623460251096897200680720343058281572702685903518532754569695697480711133814836413253216822972230432454776298142440864836576057519986952186255833189388918762163463835621547743995937847151391181314296729183265316470551921794764321583650670570606600884021468391161559764482684950360332198290572831829683882115404121064246378955863111053326303712014980270968820350791642598175074620668427024392281931504112315617082600129369277568042574217797065769507249397612835911174778611187052827419790552886779687701024166793687725158575743742104915069234546569504358795776166522432389760339951219901732658079679584703082853258147179965625543631602843644376221042281437246666572520104016808720886993129303786819259989048874617794650202619714487438288807453492349851717755695062857426425103926269788019125360491780374)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [162183666115914681584691928581572012092,308303831273901293109585982,3109856503562993133414639052864,769331914299502774806708160719929383035228357920073805,23204007592447390921342438517286991,208698694095027766174269825507474253904,24015403004543193405104728184105042,1611755414727234872059421899379363935594580,3070159005391055660314035693655,232516635369952820333707712118177806564862101515787793144530409566284573452377,696982703574049205384822085774369082189920,257528799168047884085930081,6302379023333421473590946910424874067750282070609943111783,769331914299502774806708031974165297355679768411154536,51629137999004696420100504557305615471330906859698549198989417,3763492480381246622286159456362,6302367041941526769332166843284227856014110982690686937195,6302367043404500272176403243542743263060900062304094431387,6302367041941526769332166843284227856014110982690686937244,6302367041941526731216552684710198650421390936857893972125,3464762924773820058261064874506148414172178764490556675801362803763358,3464762924773820058261064874506152402343013294919754392141367996623007,3464762922563471077784562346219271283255931785764205429651361953523872,290170534095339431124183201,275659882268902548737271970,290170534095326230542198947,6302367041941526731216552684769648786526759941153244883108,51628990807584986982126007569974493250251688448594061607348389,51628990837528598349218453685254917903926755588999124928997542,3464772800412438307418177225089835973396534359536117605268263661775015,769331914299502779459087364737232373427628650643368104,6302367041942106605037559100334149496286332936527583422633,6302367041941526731216552035514635008539408695358764918954,51628990807584987205138906731607589914647540774377044317612203,51628990807584987205138906731282992132826599783256294753085612,51628990807584986982126006240422038347306384351632590560864429,6302367041941526731216552035554258761203097781188934543534,6302367041941526758439807950576254077125785825044082239664,3464762924372085631006128921374189549083619549798133210800348542052529,167502525477800362327216208232658151602,80554071835523829088272066430636161316482063944098657633183925,81357540857653324226043047476806742617743165440990054050834614,82161009879782819363814028522977323919004266937881450468485303,79750602813394333950501085384465580015220962447207261215533240,422944693014624008712477831077681360981649280327545197196792342715,3464762922563471074791406992976467818878328638648139731933686547130556,3464762924773820058260699499096819677019110565784608729865399039207613,232516856239355389703564591690635198908166909779427418011961904180982839552190,3464762922564157647761318599117945820073371185667382147999771733043392,422944692965554206330428781423515025040031518150636541525978556610,3464762924572952802728691313076306967696291641714634011065723110336707,3464762923367749308446929744956615992025806864917577695937525286480068,3464771154908175336116249664013916752934241643420822811869003864385733,3464762922564157647761683974527275222732992063289913018260971823868102,51628990819569666229696318626367900019344337504344574566639816,6302367041941526742106254338252336572892737410828699216073,422944692695775128031190281468743545901818709435947047412072491210,422944692965554206330651794323342164421947141103114915379087190220,28383337861639954922088560890598680360304639760909008684177345881527429325,422944692990086119664690239441883423383565973248426286947063081166,422944692941046262356758788522431012283314125821868629580284471504,422944693161713635561351763722018507732294387670113824072604625105,6302367041941526731216552603580584414331101533652382951635,51628990807592660311742345957477710265978104050505825687742676,79750602813394333950501085384465580015220962771503823955568853,422944693161713635561485579082911426212279642320659710043789502678,422944692916514353407671297523823574905842754200935107602951743703,2495990595001978371716375029976,15416493386689754300491601089571035,6302367043404500272176403243463510264843357266193851656420,25962128096456822802554303413790966,696969406425897053925368457537443566364961,25962752094399687247816815367072070,6302382016488774727276800240214621443163127933962131122504,3464762922563471059825263780590659223345689422517431518186316719335753,28383337861639954922088560890598680360306668299000370869496853189309376842,28383337861639954922088560890598680360306668299000370426540781851377805643,28383337861639954922088560890598680360306668299000371164698834557056657740,78746266535732465028287359076752353388650046623070342148827469,79750602813394333950501085384465580015226423494184587670890830,80554071835523829088272066430636161316487524991075984088541520,81960142624250445579371283261434678593695042978512676656032081,79549735557861960166058340122922934689911738487838487403080018,80554071835523829088272066430636161316488115358952732925143379,81357540857653324226043047476806742617749216855844129342794068,78947133791264838812730104338294998713965912365169940089842006,81960142624250445579371283261434678608203186173860712493132119,3464762922563471059825263780590659223670247595092818655596786210711896,28383337861639954922088560890598680360306668190037468453143140056462436697,3464762922563471059825263780590659223670366454264651210299891510454618,3464762922563471059825263780590659220911592275597350379067028422142299,28383337861639954922088560890598680357646183858467231661112526184472947036,422944692695736213357576145091634179639389912711051752120156727646,3464762922563471059825263780590667199606317957301235792808053973264735,22342886058450699796134426778959962825898440496432301353182028036702256446224735709536,213368183010155948604608351713765969076707867851117471821607069830517304624101240269744482,3464762922563471059825263780590659223345689414051408879901179486972259,3464762922563471059825263780590659223345481428035550739868706029218148,1904773560422846551832571877889570013400053526696208604634650650802270050263509349,28383337861639954922088560890598680349671708408837262528301513670163310950,3464762922563471059825263780590659223670366462727722423576430743169383,156175100137679989595742638346522969551112713218301321178422354561038997556807361975101800,1385312291097267751254282869132003830716712344174584975667444862212779791116221241952888301930,28383337861639954922088560890598751151669331458711024840591996940891498859,3464762922563471059825263780590659222047407213401843922808073152145772,212696925836676558186980704946484160878,304676167236186241732946287,85080895838114635157125880259350735217,89893234766345910418460086647940982112835218090356,28383337861639954922088560890598756596187121093801005327637913279082572149,29856974723800044138097054733085046,6302382016488774727276800240214591219722255370313228102007,28383337861639954922088560890598680360307155245220932901477799945254611320,28383337861639954922088560890598756588209643243347904472016830056306092445,162184314865784846490311425783475120545,28383337861639954922088560890598680357648699273458142079312117808394873251,208713946784002256839533280177427556773,310730685608860418178689446,696970071039894946382862043457019874257319,79549735557861960166058340122922934689912181209672061807798697,3070233960267827496788071066027,9456463366119341968247645978637839347237988781,1904773560422846551832571828762910834447319417691015754081770479904472391654189486,422944692695796080118440044381188073199816937177162485632735685066,232516303762554511927100218430201848953516971791918695735529123547353764375034,3464771154907881046076703636831767846964392742973067110609042862811646,2466232878129825894652999117311]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2497976979816781093492042699238578866503897008035120581975991539258316300243423327437090585254725376748799069680051562713435843781788419129324881297426099714271229580104880452341673137527521182691523565779239358923789811523232291361086560098528352179894024675083109316957267423035409439288605490263377929099853827605587590645831297094991507463018585351934234443729137893580351867215514272052192425707420361472938567618383366051810037995369275517944417816076476582238521813987735787747077860716035396144948333960078972099438197201559480653207973287614345477658346113398943477629820901394294515598557471640885642996333348536676128525383622374940136000000620085786119823834378398711428365700704738694966850385452984100924595198420228569660915480098019934893791549257544657666056932152374998193674413880911671862069740389198588855713495346444900683873724168809059177937829202300079968275176774827184371483912199049240920521348310956209659233190765567203205075462308579233803806610826248966016683328458661116969915754810868384231247392603083442058160844779199383307299635004789274258770895031803628811256223495076986507959876367743215527556098696154034046083743208211021074237978539982983757274773990773753947679835880578602969731586377851933980682486784972526632648872197568299611254086232559697605597715514500605576734106824032984909417795734125657189198256718814478610416904580172557095224376132699019337516221002930348505816956182401667252258695864339955968349426872614320426255866827035268206881511401175534646731084775264643192471774816369635462296929696035936546805288947828620367560643253775862086225191883926139140576508825924291290173812271961256687466867678362268733015190475349036412413595417731841668726384002831704903452777524834420246369883433116534989655634688120871324507727367535900632767425716810252968927518489207524359551802505323750561030707563196899587295434432400199961484671567856106843669401696487004717462227920746282121261275749827875357426325757379926492302723607898092128469287553459166105265267269939531348757671584861786256170904052344941859314334197439971376939357074530389534086472258826327667536619229758923876777975678283650326698830710554887424138474486532872569565368817739105492218607777451969807359189252146469049756581722481825314090477202910951124608460896874171939921186138214334245257619444111440073916066283533801447578903901736917051866417564007585260230967132802894254207739121063462072376793611689407550926505926162942294753479496183113589702037594061049008757266243271579044023485227711211151720398102489458413208040042298342564247959177299037069946786476338006109704201772187689211810276815552817567956708073668839062498027541748020913130887987149394961162264652608928647245397632448658327312512050199248644441631888495490482095186852034939861702409352719163983395673973314541262342762218505637520716770460836467028990076137637448581629539615460712983589252956142909067692220172452926371664048268293744886420533779209784565940204794062407773597675706852106174722842439148160460008650361942810216918641901257838351498182686715400494509870893404190742746157532599619172213963840587043239469961100687859292558375136600209637835330650785383829613409859464556965778401009813527309448600937743819889129289087570371306277214960587413938103537988698833586913300553422076096217618784930504139846465330486553265865607496628704642808056777183171517654111677292121650465766631761314151792849)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [301050276248127121098680843,51628990807592294936333013230125497216774528464009092484344371,24340129601038763005572956227250740,310731423910997518628825653,28383337861639954922088560890598680360305532375116588921074008219298441783,769331914299502774806708012162288965745429592703019577,4576211425201859133,18421798565158431819317093642528166484890036802,73724585147423120417218727538186220255768752635375863375112771,30992789678531565426005931521190468,19797889998264751588655474400471621,2436561008569273250905637694023,422944692695736213357576145091634342017567020333475366826499418697,3070215825937757376390993586763,24339961177118580614623372737948236,85080734083975371739830841334800853585,51628990822562822564253581916737366243083921589169912324336210,51628990822562822564253581916737366243081855553833656854555219,51628990822562822564253581916737366250338952246383584136702548,422944692818434642446365343064571041622248308811958390747382983255,36750202129710532733534,31879811257309774588511,302267762221753456221334112,51628990807584986982125995605462158059910701504197859290163809,276876482852898336198142562,284125610047548080298371683,3464762922563471059825263780590667200417653980921462730568106631277156,280504588657459513487665765,422944693161713635561351763722018507732294387669771535107761678951,33507808469383044645146487315409512,3109856504005696967994166815337,3070233959382329738054484142698,1862087913304042560185091041899,2337507670063300966395765467756,2228549599512852503118748756589,2109703731620454446423601916528,28383337876456929080907799835466920488423505059091295588954900265365187186,10385237513598046985390305850468979,28383405302655687219673412071610742054219593469026860058853343426768054900,85079273245348761317871070309357365878,28383337861639954922088560890598680360306911826564898646548460007095151224,1267804152256100289898003999353,28383337861642365574381185642003046812878237029116202365110733191500835464,696982702356718342301898281168583326476958,183030554903808468272133279746451294922523655532647598154574587248376687905389862736505508,232516303762554510721749490815785014035958912932498246640644395009173584390845,2727391323172907025031718062487846142280164378259530316607363100456365414199634626,24792463857899012740919868822239084374903745593520765180459264183099406766786627692600387201049887268239845846291461708098252,5709682288401640689646366534165284651285621453,1904773560422846551832571828762910834447264951906353435813180154892784551957670610,85080896313489655462177864517324024714,51628990807584986982125997599466450649958451148655009698458541,85080734054212826543962378118666562478,2773053392567967126222205529007,22716853397962448867816568753662896,696981373372468005406674243852929160719281,301055737060904061247466418,1802636564730466371827248966579,10385237513598046967382504410753973,232516303762554510721749490815785014019625356724055633397907370387015924853701,1047160340136391315714888911900530538163017131291325325090604171489927715972951810091818724329,696981372966463275720961035451447728974829,28383337861639954922088562718769349931822873808118380426626701780119759858,232516303762554510721749541711850121425047005220998642008504302948242242186227,5890280128347566513706082764060252261547419054791113840254713221076384190813671820977316758874166954266635263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3826211473817859834383169501610835635750145803722564462974623481104075118415041691508444661096710707980577917569821910017731654728376068008875958037845910995486990355846584417567353967908068841800282521256298849921478159684533604521132277286883631756217201433268495077258474106158145843407196968191596982125649370806465966674809761030368820262817686817028661698114815375875368366928736124083733236060307672589705644419399379201905865101474813914923295905638147161820736052192211739264194437782751247159687831654935973697973802379316206994571436000940735864613198395381443788412947322301211892131689913044202486310380350182201676053416548034303323097400342214779799976118252924919249881394433036026228820441593075935510381338776906043561786761231713061557209282397164602347844680133896765725690760293402378657484516365170593372449097471406123640647094677520647761282967564882607568489027545823499777046681963309812135917676826056743702182436269163835115954335336789900056182042660364082953542441015883873204613315941750512772870062133884446207902746864238902807338760437082295784384883474296069193158366272925927957171616280223300861271831726915171759289682050571235373610466927576061529147598412541943591093905505808135778414262266770626524037846899234984511945188567815462203356688013806470101073121336140441249985037698549789669865152045465313698419164833429260645837904135149664286242376051440748220279206299217655629879278050073848456594643087828228458589529180190647321662073491101617834556343550880078903068763396666798488257152415133372002464204735744868319746551120710662581151685446327187623605319678205347402690400963663290195593648974490947246993947194462087879240545810733574940277902364631817207899891076822213008863196814240296883845062735406063258401069221856797881418019497195920182134157155254958005916244650486734070988741736032791528032640453202718148493442599927888185315889031824136198586511477066633653136719912942979300545940518497120351456434064536433994746366579300503494161114087390231750820161816464001954412308807388742413439049471275465442356611906394233328194066069362131254805369350444630654708012283256039838553223866707830461459072256441110357162160188619811759782439321324663806571178992709726816345912761513813581513512110083246514946255442571346286837349997003858190161685324548971273225937370004896783279008139339979068830514404422431942537219309718538896767316438412238236004960447940704534116402659366657199114941317820669588596763898836110804764150278758990934627012320623751489944629287325969558116626894942362817105007028986665710993834033145250486450043358250775138808432504475438800056767466906968756491734972571055498337018817061419677298948795369902592714983820807468240251603172046313643884878900972377941116887797365826099861201387444997968559120141070834651182413080858893366053954812647516098213597532752205966117488645340646138118244713805501857241691572278167872451692073102097514894259247010983621852008570449745880402264329312797518833540324702306449187429735239751156682373342013386109347258982102406113907194981475085075412788540856038642799238079381766176236)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3070244839714706269717056498733,2080014540567569833150925644613477519567920,6302367041941526731216552441321299123227566971565251013711,15254214270175963456093280316828754,212686865038479993867570992698153217107,3801447146244123733,14273876333659519195684755617238953223593143382,3783299521305122719464814521537,232516856266315336370715225497164585708968450485860009703528860314273840409828,310730685608803243843759333,769331914299502774806708061684729339528132285590449384,3464762924372085625019818259468301593344861756338000289725078001986793,3464762924773918236760038842954027192615362749430092354888028510268653,6302367043769875801300486073820479277719862965545553145072,11330150730903740616823992627391171860297460981,3464762922563471059825263869951541006795714944686110961577297110674692,2179000564984305291657923144966,149212574827942976605567286872467477753786635857243048196650587158894383591012767636204812,60065611771221703075112049753286338134323975773368048983092493,6302367043404500272176403243542743265717501530454665506063,3464762922563471059825263869951541006958093075851453493050097991462167,769331915280915244595734321607234820873517188513049966,1904773560422846551832571877889570013400053530023173153466577801666468008143138178,769331915280915239278011032153308580126767016303701379,28383337861639954922088561622643023929000130520369256104066812270712499622,30830530399283172329838595248926119,2831117513977668900226185190983217756210764210465631286531705217065810388057370025,1047160338982605551532449930637441114380469925733237362834033035496278588868593269964794310073,3060849019024504231946550025246451472029658603751433936720670246159182078292143549,51628990807584986982125995605462148156390387221131466277400002,653316938247341361558086975494395700617983353885425234494413385155,28383337861639954922088560890598680349670815745099988952639945871993220549,2931576218994883743416842464713,28383337892911171062486113774934685438208780427358692377342712223792147914,301056327482821820817911243,6302367045231377460412118930955795603837928474955211910604,28383337892911170375844293616115829313079579653774610177739778405170458067,2416730997464690779610332048852,6302367041941526731216552684710214366457045927037165153750,127827189817212591739801016923515761047739812087910903483949723388706843573486441154227671,3464762922563471059825263869951541006957974208213155758438242216881624,422944693161713635561530180573308487508080318280369591092690333147,25962752096824622490820177493929437,422944692695736215550096346178545967085519936371606600517835599332,51628990807584987249767620383123286997741623830346572957527551]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1972492652698638768859015647619746305868738556721573299885901424364001785931303077875590157901578630918348368017190589520642577880103994166977318864453210436566045661361213789515627702229065025743786557266921418456299663877156196322785094205853315392415552713458882240406228408717510712592791141508959388467397890560446810730864784151825161096482451645577994588440144144453487187344088424113900697337097903383668069665401959635017437770720833755620385868468493813899136252845484357638678983705256221077923585863181072834907194523315707372418770891745881364012995331530675853125391875140558116377745025505775193973685009860706363848022648221516447987387554173165778624196012183382976755197767237733295257564186756716760922133740201496264081759146915442829435119671852541455641442824410718931461124749696122330241340744332624051533709776586328049075019589076694767724737418410283435233343140630344071090356980969052372417624215832496961221863117541416401812892264702996519998642878961682338396677899068074581489997285191892111771733943854171423903812143968396721340443777244037393807585227704238611365460006941780297189584129067333904901032511469881159178279212946817727583178955385415947063633766563361826169756887648085131960268854059763529014266797471175368325479984318819813375041844475864358888420778524187396100324636080008243538480858142656364728266211578642514392588116232673977407166530527685157655129619710789170819973804903076765231000917509502899086644404751018745479781153791370350097530653020421647785327388855239925370475034111262975113193785119152926948986290637188585420593769056072377923964128595078865345126993778594516974828578728183902761612209793259477054534427338504173274490941758899181489374304384104891788158473020466790771492129130495213113928897015897618670953117459650423723629201752889583664182383082326670893338575818886183615608995377011195711514981186269313538573549169629487669262057320078532987354924336293848081427009138589572073035191794318448313796941965869107758562112223711134341105947392748217441368851550992707544423650309305454485446026425163994555205322685248268249113693782012910016359361677491376073531452292471610079175481257835349215989835306277963400385049041285068208189406855881004650705436824685371841377020038980054473803390042507118335161272739718701872462985798789985837582633289823086838743780729000030626714832413792918129947799190497822664094207837818946705115183989965475242324091387240580672680349872094344526696949768019577903491510082063381203716335343777462839664394533877292310579136983690452539595389156753643483775828015780040746216874184390174667986979452467181046520768492978922071609908711310876485720885583912560083987000689162868462800075459923049806026450805956955252272818157997913398299201782545802245556637134486799063033540209435373644001380406697820505637858510952595993126360920856563293572250677637379342854558889878276358923488978363623624429710525035309370309049594851093)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3464762923367749269534448606419835397791382583715054131776945617415692,6302367041941526731216552035623567685152950097633514106511,6302367041941526731216552197932391132371873440077376663410,51628990807584987249751286829511012632902090880914236617568115,51628990834535444289576786681469168709971961790459941190152052,2971186667128732985179490135927,422944692793914713427001907524262038588697809718086276162006593400,6302367043769875817643344281996019935072170771692389707641,6302367041941526731216552035623567685152950093235467595656,422944693161725620240510131050952524444114710403717076938097209226,28383337861639954922088560890598680349671140501368360281529643147127598988,3644650234838872595242509938574,9541185574693293067929668515126020589516251979031837430689900522657078864550406187149377811525248157366292324970756111162760017443160438814817202105,2816296126555548601013786699010552964609209163135708423214215293963297663740555205,6302367041941526731216552035623567685152950062449142018038,6302367043769875817642679667998127477135718868162249535480,51628990819569667166354839554007955025728507244588144899960825,127827493559367301619689334009737218291196051036627489569891415273748054297971204079497215]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2082508034523431805796138291140681275645619987354226403506164980414566518143070807713378480046049547048772874179346883554182971194915749909811139594654952141548542625881770725524890365119911783836647774976036967445439242745245055050815801325601359396765536251276452499908747094652697378931103310173586746734106700999355723290193555209254099523357719704574981204584257257455212004552588327789336338462633616575992357130774541875209179847508439267566094821611562548263345575422799828483232536799134716736094008215321331677538683877334125124841280599025905424805633355030776973361088042639901796227872685468182656812870832849233645546049410999952070594487514341563800110714191493118163746182408432849288349372813957991944773490334972943160939729501897580129120706891918637077016576246581491146522791953364432300484550405240700277400180949976495390755988612973573719306231527341710524970914498160038956962602398108985078680854698405302182001025173378430084684504082826308921323060825881314658809470908558035464664955862369634009860984942443269267712621698969355695662734229113852173275477572267265723557707755112816963920512201260365105442044949632095195194282137922762301817106259071733846374124696351907440112464434807716765635941153326964814963834684223254125057990508995070596282139690367493770111868714940092523922458761963480580563375606940858499724094413224674094274906102647871815808476084535497054278138919264827293203735430459543736429186396443930410157829182455463973907353166187609941651844589732327106528045913643245565992839501366196987813715052484356087613360046183674834412164310125563950394918218484352797552151547413525967397289010569024627978166202794429319141967522210933465206434295729914712925288199250885942064266888834384451116012416858251038585219619907933904293085135782792541563992911031053395998515851212487938096052054230786827608323403298531473992125136999705043926135349700749544042009311757033589400203987622348939253436876940560421411655763709187651879634136864826428623854714929993885882803885512388147743700647625669732433546360324728347265984762242889177833913031908534282133948293109114509764715495474899802219545825221301547408140208815658011355426922139266972217708367225237011918899555052122082967489532534414414667109902249449574994313553032803413102588467605246371025829250008935023339134110128183936589275183687745706109993875623989814992225077246984054654994469915165408895577618725407585730810047635625044133502183144179716494825327344416807660365060849049995072411229914285646451625478610613978424301910668633287815105173460111057845466711011562617279156400321220867584203918355898708253134974862447781496817291803066979376655047501168057642544183951620209029765396153310994117871793667056662063074525925736116904800915526361335904590565218592466352079859377929670205818012989)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [769331914299502774806708012161080039691522223345774616,31436620992189586911257,28383337861639954922088560890598680360306668299000372935622294430192578587,295005499576070600296902695,51628990819569666229701764473547998161924866905359816582279208,1355847134209430248242730217326468611092528,28383351381115844122973455261750533635209667382837140200745851458740858936,12750672006958704053267371124527197113042897967529394319977160911434740130881021433617021620498504,82030480516859892668646987346521336291343506069614101685796302957453596193595235049011860314321170505,51628990807584986982125995605461910470695690360661450247417980,189001044261357100651931676083740218490833213563608996680210002171365029360596231075508354,406213244093423620266143875,3464764572890117690793389086870887993594277143496135445192812092764301,6302367044866180495159252681514039168667513974592718024847,377257299056305807858274438159506673548930296631918771158708563637013530030236,3464762923367749353351933105780236686927336917691521505622931237286045,224887064042325242608333017,277154422952948692408208216586257215772,769331914299502774806708031974168986974816046717120798,280462349459486800746383067878806625577844065533509918222055472718641425068322,28383337861639954922088560890598751143692989859005030019743546978107437347,232516303762554512328859264389745547613781723607070254697675245224274364248358,6302367041941526731216552928118949949089889138064355537336,3783299521304600310704133353913,149212574827942976605567286872467477753786635857106924615490219180618180709977403454534077,159656362792548496090830314083550715437802216757360896185681298837628911367125932016611781,220050179884031031414600135,1524570024501010833868859918431609789493706,769331914522689919144131098966805319285832909692645836,422944692793914713426778856516133766506869691199276836005929595341,28383337886329152882232159774009404905301980807975219255887132933227852250,85080734054237005503076495481545601506,6302367041941526758439807950457406997651110860137067491814,6302367041941526763884325821192422413065104579045358875112,51628990819569667166354839554007955025732196863724423205925354,422944692793914715984406738178767485518846792385468303184338661871,25560142386905170935836003283475683521232241304531482350255841242390168520685179711985,422944692793914715985343396701024434699291015472794998461141660148,28383364861089579800606342132736751856058502418435143264808118365541675509,51628990864466996528474433018238221256596306039233708427620854,32026826679974988853751,769331914299502774806708031974165297571958109278351864,51629113479076042565851547568000477753302814530578158221308410,3070233965285395930238063161851,374781615018857289778672124,20852832867769480581868876119585277,3464771154907881067028791154236305735227527449923759969611261345575423]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2121230905529919395431407600678563451859925169763363656866896127165263559271922354619084522946547143948266920973372314829664732555496362642277768271184792161794348670414186918105054304773089388704592499221184744054763761998472261870883583634010249265143823717507848406862825988850514558872544328697734935697185128770716723084184787938809440934627591182237207230423713297417635695348393044488209838834882739952011627361771113265688629654368840900226306553396012028736191916822992389839108816777326940830189553923389741845194296131232214199808553925760914807586610866499198165923111062347898626358831843099314941153232253921229882184448089967395082421464726265973616166102925749576452996026171025861176067391866696076620167455490102131137980705694713816177934675805852147097378402385639298019713003182735711170601647874230204325482196371876171506670126276292086688962455822246528874272350986698366055071561430957340768906956465962781862711929243986500782093292430179752521681234774361151592038043397243121026012837178925223898621436147484973664994908581495275791978750747220979010455764365834604786185542299225926504116260912877202568273428138143448432032601381194695876700392521461411565751978851144425227272788425050185469145982838839406827587856434605167561613020092569107989999056088570363241444733059435371042654945963364560846720608627870323775025292904525290351905417888403563750006437030592735716896737351745494645597562511431346381249496436715131064374562851871103629877469561752305290552927740827362092744401839278609292361648099469404895715067712419601034980021156574595618765654456695261835731665690955127050560394328953866568489350828826181494733300839609678826024932677112975309266795848848355626097860548180899604158853033258411818191011339964453860305011322135170543095355765379779633743518851074402085589244420124020362448592571085874200284891949747815435424181833466746367310085911732747159334066374911830253893715573203206578053788619822782084656980350345122761095287652353502710521327716224995256201496358519655634010135467172660307356467597271639289358822634694318462901322611568929637633984089441142777823359055964814329690191650778282338048122459521042821396598737103282982197526017514341654942859717268013646642563698948936215476347470906383194556299456194378183821688859654197507498180997612887760736753399829549033083229462769662614846276576815973831566403417963355571432041196436646013001934880154954336201947286375099508779453065892536545240745190436192162911546012612423258571244668328457810661304861404761945061438913644477891789144510979593453529267094777987132227409487368128012028621488813743751996207981176864220028291229137200766774118532649054193289801071466643228876192647433244173786322289343636970455938880575843583610669706391306290979541246374564108932947571826403610151331789810022656679810315985750979782310046605791638766949156731523731558057006404116167838111281306803378487413617776991643717124110854177453582267917961102925729461964428)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6302382016488774727276800240214591219722471648654901162632,28383364861085360950620236481126964319803774101930583633366385136925717130,6302382017585971570720242854379939808056492246417720783499,51628990819569666229701764473547998153461795872247053653684879,3464762922563471059825263780590667199605882164929378927465060753519308,51628990819570398452543856874508993028490155979317728546960078,26861594224124881777360,769333011496346218249322177480653858875449314016277202,83313711659432635794570727639509285181012820406997,682505925914072152430259294988827957724900173118485208,422944692695736215550096346178546291633801084982572061716892660443,3763492480381408793662777602782,6302367045231377476751654069141873971507976763451347612383,310730685608728476781392608,159656362792548496090830314083550715437806601797637804223490223362721577665616740080399088,244588336937365125875562251695423992561,3070196483124643542324197962482,28383337861639954922088560890598680360307642062671547313332004152536969971,301056327482821818400781046,422944692793914715985343396701689048697184682335066516620456538871,769331914299502774806708012162288965511136853326344952,422944693161713635561530196906862099594273437466828336434752303868,8564509849893042432369527083070680216254624513,696981373615817306568941990845322323997495,51628990807584986982125994940847912575818130517360272865178479,4044414944765291705413409839203500027145392765506284303704633155466237,10385831793727151623679987471004670,1742366692500943355387313510610925484684287]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1126665826018757625635378306025705886354330969677736280531437713488632867131002377015680807666552692509967145474305010267102502727121227529410584397968086204690427074501087389973950239895909569556966034075254126775794472931817287675948572513388366142679504413311162812372248056097654597405221252874912790035576867304971757528530587286458285953048100344638629976947678583294703734315387495459252860933375017812489519462521748115989068860410175657639597616279275598466609590213715352795183023151606619569064874130641509907464641986893134569374576096124179212288766422061316666700156066284991518678684718713484958924755080294820856350936856189445867284117611758313973562663930346376213712038444906291423567098212036469233962234462531828793081469696406168603705395229930756750242445856054897297847238489287044326303024905875303643280666442036088943894637307060688527762892921712185818292465805630299131163161673444381837634666372501227641023003246489520087280411263711189027414140179562008681917161720775595252595906378585623928275420205849953848849214657643734817168780768570434635872508526807980018565627608288441951586048371341224077288012948815742135153372894184429592636139646945434702015839661360377645212916515256891042837327093245258452596664633167643588377940159538072983124608721382576613884962662210612524745967053525083347764111490514549640780657804184770816551896149848944340236788533698319025706524542389229820685354186529757692249797942070826876962673561227600908096605091970085149156075478402611591136423974651583682763351118020153098042090204384625010933341258923570459029913562404612593749653056241266351027455199215559054994410392720376191361064059405004545797693654427140959064234268190357212465404997369234702076575489784666361972755574533304818944768116906176128224623178471858101867777882712261458077145139474632719972227581594055055723197913640960051863892131041432737069186633505051624201688112313441887843044115034321947723752730775005472513397415176116594200975067676830699671089399912415122457504800050044301744148056490200592522846827293694180394460956855997495866740935325101725082593985054015188144945776175082629629222157061888335960065024327656498086953829114533614990623216202157342166448657505701461491827397944239523449024750904497053265986888096775311974470012911225096159013001356191332225162489738328426337777226655689067343514522014800407065608992388557662085054247996630141299755933091904037592179095165109569886489723641144969849388879205265289638870611504792922536172402805309706408898058231949941674685440762117215244754278983456345534906684118243091155862095499041903131114559372557187945410717361032919044056980373796070952955500954294665444794063244351721183660985578998860710247002212157196316529895322927819093947427184326190303761438676745166590933378778427149124398268434283556079660580370947123401231614)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6302367041941526731216552116802723703102799135419149530139,2727367802021033589126665588415433390149715405418508739910694034407525447932982304,89893234722787773367068593509514224226782166823972,17971592026648416752556855209946312792161053414793527765229289545784372653818605286438,24340129601038615233457583826252842,15879818458997718318114331242033903766531159160,769331914299502777465245371059858564071918063980950748,51628990819569667166354839554007747016740844057873552923473120,10385831787682522525606837301982535,51628990873447925561928927502628732544159571357423853777499524,51628990807584986982125994273881125444267367020188985864795619,5709671416650001301324402345147877736311993828,6302367041941526731216552035385879570832698245368237045222,6302367041941526731216552035385879570832698236567311824361,9191372904381990044019114831767384924365418208140644168539729126697661634390920122873869645682274949674921778751668075474713777626156381193781196287]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 566970382595994964891823472804702038836477235879294067318985691391305484776019831788328826903487360023458833012022878781644726469622563563772780996357173098401457940555952844804596099711375164956418568660299244010917804809871503785591364902014178686093567439653408521029774014339845314424857764058814045030527700626520347231486149013965336764228349457236797104743794499151993154886994723443531357491324144632667534372637376762074255618838432712738534022852839818489703958226403612746946047041687515507599393539120038948334765496209962439218005093303887070600617349498144385461944823598943520294791011454944290594203575341905965561511224868356610132126951265536651728569018287716778859108652554991351820833611090940496023446281763649751196786470708423643726458016339586740878123997113206918186502948883993910314153720024523851061843651596899021273858210099528993097453896688812966173293700843827297438212818967605581946697487513303711467658978314371440143001568752058530223262499702659851975908019787083443978911240162075520083629007453813522428677043253734345454010460279285519453699829302747832156897312558759031524617974951664590716391789945164568731158247439651690219883032579379225393670360748203497561919006075775459077488286926083877678557610630467504772676778023561367427241025713276821758885678602304361106354243476928539397664388553823970603041276533986991169812903611512767441427460067073626859693539291562854502815483157238440443490914056937460775089556747033871626070151032030746518237684136197706887762767989115009709620166605313524580809600471862408491513173724360193685503068528638873844281856070652000705064765230825089316551445119622803003344317074389786612589680448788952648927589400363125062798981185204457838987425612756016134147865655936204218839320751648613361610785142786272952585084716221409918963958727135317099952343262700958152678377671911527496726230435953300086949850502059569733213874215039915800934348500555398459363076093988120634247897159928306717129343918142321114158237051760961777466074397630094275832743574785122137670449611600987688068095855823501264285874080433656622376298856760490137902811945924011108087861932247238447059499868734311993616230715069833634314762109341059285479216279482872340508556514493527091291817394934055511825593184587909612858605099059530402709937306332564388730879529687490022378974392153718296703761728793950028450196958176807134807794646827666970056744839004371584439122860093317996527078679071623322895576885559359144694115433988325728075265234938099184629846262800937625191773488632374551846753079861741651127351309737173059795076255032533199694290676483669226139847573870803568839817893971977545157403925436782313520648445432702454538890624834742318875565253045700970002135690733709462577665075752941315070225571383721063664521350372599277967492337970939227619615133516491228055054)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [422944692695736213357576145091634260887928600414023291418086520351,2773092081736095763897082099253,2334845142960427283427717741262379336510519578547904529028626559831430477778070720492000788379063774324390212587956533685005012514442,1904773560422846551832571828762910469607204204276215187039038199051027267992729432,78203559401435169260532984371869359231648995653021099971940095774554113771478599183957035319380490081,2040878517507866404662625276580746992295795096241918113989433358225529738915152527467881917627939682130388682661482295053607497807738,2334870184586118725544973835752775456228310389815903174181019025770654538138369148997929693624014597165117649759523574947700175091711]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 237707785039716266114181779425037466939614001841500357354068963667264317846716044430964321736629054674429058964969148342195453938265425233689934072179409538084833805234502512249719119761557890916072417904628795007478929638121466457446805939969299610192242284247923387284349006425008307209494902804081615712216631232283643249211484427720879590383824796150971302599073046553238934290183481588827986634996526157632404906525050731339021779642427199744967094656992513028798495125262312726899873675534284679006481756945688269856391147883941496595459230177666673188191513302872942291054530585456783386137672093077467632582787700997952935657360426180852895491251555216426639958885276279254237903843594545770574731756441704108918834552562784611581879011565405609078584579155865899880387629228409943769238466957782500073551945418131655042949043646440191515004112208349031441529464237527882700281552484272619856817329902536514388115881985744453622118988340924613213207966688782697539416689076541388238756368479956768417925873359653816271379471173750970585821835391451560521107851964266723654732596580424937850154088411121473440737273647993727704482164381510670169579826656633057017392886116535479306022342216129351513539948373888595713906355251457375162730270537852424089913737582061567474745765360384348696169582700743555360356907315653342429354199512488673205659218221434218379941080621798352646774185933808898871872627112410188151462269399042209351794129641661381667221638484080227057702322642903505322081215574857139670110314780797994762432206531443342089481106063393997249979603578139075858274651563699892057353296833819879790049024328108405806653814657622949626471296560125427835547317631026205267574382638444380552179778177803046458090772403614582711356051558536769441946729630132134334237338554776928987113036581843359511304657969381307523452867835564793987348602591764984838511544798897469780701167201991010256703831331072409520030006076861993657734513410922289683458206848882990979826839390848330583760810870160989730640326535603074683752997353611978667029841506091197816859429341184383443537376885947857683426093213403057803191837273639077981310059807015989450818724031452513355519401430832092116155015799930873474081726682924127133995110783283008704554391685317967780413861854218478684174888962566822330326353545737776474088517341767968827742030422520459876936977511231357178772196668912699315511465200046042827923793528297534398024252779459264862145522999863856872898289557587301924225503871935368847296044026002992899031704782113624400946684269103592195886213530309465705042764305926337271832925266461883152526794518219194886886164437205019905610249417458556188148992390559676653262938282931793071714023115411579695607334647718035981752955782728295454839403869903402838531386565607912)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [232516303762554510721749490815784969434473169467311424199101342653196175980618,3464772800412438307415984704888749061041071865408968223046719261948020,1904773560422846551832571828762910103696500748250331003661350590802371652210407655,26043881732821378235887833511901421,232516303762554510721749490815784924767639251657799659958993036773670503069983,1904773560422846551832571828762910104008749303289814653967890021493798185770957221,1164688805314498273566958862633244435693086277010339683508201848746108353339982413458373541053455168607102495057810026451073234003366926868888063]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 362710320220269307977784289614007140473032314238904529733587382229555053043058667601910280288752405285092185696553524207926191849707657504449955134042357624065855225559532688147869021311922231458409628592449704552953117246315132027080092300791435983335080992117464145881836606010498992147068323147441014251302001147296179950497325931239851527996930954180313867701284466714051505885941717996680420862039217487650865464571135920978666785146399881910952085863656146498229235353608300184536094618693028382133174016624583609621862111069683948161135520830440644086089630986556735284165970140398868523728683565738966905819498977037582993448022438986601902231655862697237983596404371718422883473985971511153420671230264824168827576693657545293263683986184412925325752433603373081624409021038244296321930953578958123950146896859834996429613949974599073024867250688160279401223456614926738741844111537585316982968004007606235790081706566571366336315234971143936929776840327470255078439145865929795198729435431554920544261771205653576159292869740105723535927245890289083783133228957282127475208142503870716101369759678969649762637706498803188179002767149649111016294919948233416413569340699028562375994925965773007693246367945907545856213040800098902535825275342818471642442162503817875357087908239555603218050941702613928138950553528629702766028401937313191500391112278879865482842039651275754928742899904246780337223745262359811579919116965951122913981682143647723171556360258241876950374526663222903419561603838463890565898223303413774179412743091311166211697828755616062010067168477121664289282025003570720590625400616122292626461945095529239162941383387809256152282413201873590075554898235913973792285476774491503967051640348512454380644004235146603699742184790169659870396753224854418547197878540194913635861853002636495950746801080933870336164207329416059793861709238884779474728426851651546452167095212468019438533181423346899181580099700680108014064960489921957849893928707325695819738304827285991114331981932159331528090341802062090641896370710083561222322766723353900409875263213359848267852829101942448681694763562493422074384194213444308669496292531473526900703866142968815152933719349936637205839301904506127139823768167459115759026191657400687521582690783984781293144181536552260077179418167053143765514255295708320479776315677778685678395948467396715757357121370491009544448080248496609957475990600899123824301657121389181519796271311934475289574193369107990156421657476033855049368951511655726871185496831857859493749954466525949930771817999858123261249723494168063556940645176276200897556702074012149855324626087022396175535041514857906530932646253110997037112220252870151078088802282256901834695650167009514520410327725)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [232516303762554510721749490815784924805755530186744952876939699871785595976221,22717140643576434645281518821980705,6302367041942418815470338529058144294526165816296667920932,769331914299502774806708012132064639429150406815824855,769331914299502774806708012132065229851167113572826106,12683470186119386219771973830285345454666023871010378827914517661344052348833647040233119562087423]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1444635916256465976618204056330829436569162612361360075320422991977119170320265156159557806915393953452082729290622149503162086905718707221994674920823482088973902933044306057609552046885932618724289404607145260006270595697458478607405575249263746088955677637223116441816955372591137545838602936141264218528400960153750067501157200123101541047727605787721894031874940192024529536575308018627463045732417353418222293924373168955277356035965369174659529098395124871316183590429780595279829984618946124333449065122105889222390419025832186241771410023967335309906099526912071191626212695879293621467991868187958949687761438374882367777628065535883931417185484357589841961462144287853292005260452699360877062618395960226367722428148713765517241052204028118800652038630439328579719422025227589583308427185088390697252104425076195261782283686809917214918455647024125040292049535282684165584072599211799692684881991040502224451461204982300047555805775168053333030929847206365128652622613862157185878517227770637181480000879166795522089209846908858115197638303643986004946471938063915046312310985156450879840888791001987029114504189053106064188909985424798993117430642579927875744623455243309895426194291914961777792507314302808017531172575015438084190247684905772907665843806374987592911264871064853657230430174566572722980797483675096733427943147733588518883491441230865295797826193318556876639156532892793362143445922155218836247228468460832974019491722065778157951476160823331480657734754460796317405051165567905959730249872040605743679620002854682283435474239730096078710693029509553285805762152990562014199083472550798464526878034295243347170655552111761646463170921741159423950397229639293577272894754096631427883279202038523752481634712196247427639742819480813323276707322749968194052464538195502322879054353499500035985204598054008746090422412856536011416955644832455599400691311271483166310109162183661525172453459414399493089160429987155414838840364887390855012476541099590598075721195634550024783618890516480022177260136034418190475714682850393289249040609076056409516385100484492903352985523363808965530719917729506565858366880691646071885473513337025786317178162807002427761474467809031965776023388381972366024858450759200377618206362366454869817933643403906604886497927706145042150163425750570490575752716124121200970423123098286469111380516113637908277833002946766983989384272217784868428225147894002190589098674793419447293361300280150415500480310836311282736226484611817825287182155340153689693343818186632763213738258681760591920275606915575049489889255521421819319830616574450536609931346597600878590581973728498656812305373653612442784767714438301237394416470767291514770397064147313041329760453747767568155225888304220845938294218409309119863335700872215383559750965116)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93912587194763522315271974137214921805316211653831]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 200 s22 15360 (Replay.Compact.unpack 200 15360 1997314349924657988259353861390253474328301693417863725851612134543175544936513969593056469643436456469311708376830353335292081614630835330842810331566903575676335613834041571399398645718802827758873339275104238130527162225656701249227864385987206796561376780133359309101325678343688828480830211102000734719854637820998306249501283124944031933526932175988003962285905008541292447469086261597013772740533460364060958959982250918169578887297382279819455585297376258937296505645961428564338562498781607891295435847831495043099912595001898052319963230984365196027850532735232917121528407400504402927163607689498757178459891482099261337872486999040440329122955905134643910492635761511538495348139038113506682897468187345164207928244438545668982486550975422286707334630675325230380605828255410000492857229151112011400854032399914920270070867137282560306131959985783021133334129093018799986078041877405922167759795386358514210816699594200422415969871640547666367505253961087179348524553623138918165246225719976443296566817611091116917580314312261495256691881979959445)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804225718816964476194635904783962676826783412203154876607575580578152448 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15559
  rw [show get s23 15559 = 232488804225718816964476194635904783962676826783412203154876607575580578152448 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (232488804225718816964476194635904783962676826783412203154876607575580578152448 : Nat).testBit i → i=41 ∨ i=65 ∨ i=113 ∨ i=120 ∨ i=128 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=225 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804225718816964476194635904783962676826783412203154876607575580578152448 : Nat) < 2^k := lt_of_lt_of_le (show (232488804225718816964476194635904783962676826783412203154876607575580578152448 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804225718816964476194635904783962676826783412203154876607575580578152448 : Nat).testBit i.val → i.val=41 ∨ i.val=65 ∨ i.val=113 ∨ i.val=120 ∨ i.val=128 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=225 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
