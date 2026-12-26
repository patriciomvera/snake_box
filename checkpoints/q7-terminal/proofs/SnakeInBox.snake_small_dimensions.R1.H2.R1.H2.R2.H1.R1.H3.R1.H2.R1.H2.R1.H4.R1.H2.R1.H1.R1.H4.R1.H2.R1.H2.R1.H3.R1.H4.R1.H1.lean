import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (leaf 11545744547843))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 108311090339971) (leaf 108311358775427)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))) (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 96217938927759)) (.fork (leaf 7600842271574514024582) (leaf 18143082815497))) (.fork (.fork (leaf 44532435656717) (leaf 44532435656713)) (.fork (leaf 88520417992841) (leaf 7674566190327676371080))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 28038955950083) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46731190509587) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 99516071190675))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)))) (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 87421443301523) (leaf 100615582834835))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 48929945346057)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (leaf 101715094462601))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 1269787)))) (.fork (.fork (.fork (leaf 17044376608787) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 51131384569883) (leaf 18143888187405))))) (.fork (.fork (.fork (.fork (leaf 51129505521677) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350)))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 122606218076311) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53330676293663) (leaf 18143888220177)))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 8265006124671624773784) (leaf 1335331))))) (.fork (.fork (.fork (.fork (leaf 21442960056323) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 29139809902597))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 99517413499043)) (.fork (leaf 125906229436579) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (leaf 100617059360931))))) (.fork (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (.fork (leaf 1400875) (leaf 58826892337187)) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))) (.fork (.fork (leaf 102815948431523) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 61026049810471) (leaf 61027123585067))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 105015240155307)) (.fork (leaf 97318524510351) (leaf 131403519221931))))) (.fork (.fork (.fork (.fork (leaf 131404458762415) (leaf 131403384971431)) (.fork (leaf 131403384971407) (leaf 8781505959783715651726))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605737))) (.fork (.fork (leaf 62125695672361) (leaf 62126769446957)) (.fork (leaf 62126769446953) (leaf 8855301943827497320616))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 63225610018867) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 101717107859607) (leaf 7010591510958326464662))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 31339772813353)))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 136901614297241)) (.fork (leaf 136901614280857) (leaf 9150449853405299277976)))) (.fork (.fork (.fork (leaf 105016045559979) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909))) (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 96111964126363120197550110) (leaf 96114251522628260181950494)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 35738222010417))) (.fork (.fork (leaf 35738222010401) (leaf 70922862567481)) (.fork (leaf 35738221944865) (leaf 70922862567473)))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 15503794375) (leaf 13490512007))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 48933166964745))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483)))) (.fork (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 44535388921869))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 8855446076609906966728)))) (.fork (.fork (.fork (leaf 1728595) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 51133264076869))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 121510330785941) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 9150593986187843141784))) (.fork (.fork (leaf 1794139) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (leaf 68725718605853))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 139103053766869) (leaf 139103053717709))) (.fork (.fork (leaf 9298167940976811278492) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 53332690018385))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555735073) (leaf 106390194929471084095537184))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 128108474425541) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 128108474179749)) (.fork (leaf 134706081079461) (leaf 130307497435301)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731273252903) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 9150666052579048063144))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (leaf 68726792478765))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 139104127590605)) (.fork (leaf 130307497500845) (leaf 9298240007368015970476))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203773485287) (leaf 131407411994799)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421719))))) (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 66528440295513) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956283577))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 9187586568371679461560))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985919)) (.fork (leaf 141304358953151) (leaf 141304358887647))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))))) (.fork (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002361) (leaf 141304359002353)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (leaf 3162371))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3244301) (leaf 3178773))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3326235))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3522847)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244331) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3359031))) (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (leaf 3342661)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3539287) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3457383) (leaf 3211631))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3539321)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10469212167))) (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))))) (.fork (.fork (.fork (.fork (leaf 11275395112) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 1695751)) (.fork (leaf 1695879) (leaf 14227767303)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500))) (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695755) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 15301959780)) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 85771570872336))) (.fork (.fork (leaf 86871082516496) (leaf 105562780467216)) (.fork (leaf 13892714512) (leaf 125353990062096)))) (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125354526933016) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 92369446043676) (leaf 95667980976156)))) (.fork (.fork (.fork (leaf 105563585773596) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 125354795368476) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 139648446742556))))) (.fork (.fork (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 105563719991326) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 125354929586206) (leaf 136350046027806)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (leaf 105564391079976))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 125355600674856))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 105564793733166))) (.fork (.fork (leaf 13892960302) (leaf 139649654702126)) (.fork (leaf 12885549120) (leaf 13893107776)))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 125357211287616)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 139650862661696) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15302516836))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 136353669906516)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 3, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.upC 7 0 [3, 15, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 0, 24] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [15, 9, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 23] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 30 1 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 31 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,46182978195470,81369497767951,151742536912912,433245435105298,362878838411283,433247582588948,433251877556245,50583172648984,112155823804441,59379802542106,332092513292315,340888606314524,464033908625438,340889143185439,464034445496352,393666775060513,464035519238178,85771840229411,94568470122532,367281180872741,376077273894950,499222576205863,376077810765864,499223113076777,499224186818602,19596021803,23354118188,27649085485,55572729903,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,195732667797560,230917039886393,230921334984762,195732665831483,230917037920316,459649822396477,477242008440894,512426380529727,512430675628097,477242006474818,512426378563651,24430153796,28725121093,398961164933269543421546567,55572861000,63089053769,55033827402,58794152011,63089119308,63089512525,63086891086,34536232497912903700560,178141553659985,169343313154130,239718501879891,204529832726612,486039175204949,521223547293782,21745864792,25503961178,29798928476,21206896734,56109797472,59867893858,64162861156,55570829414,32174977212080062009447,208931102888040,195736424386665,490440443531370,477245765029995,490439906529388,472846644777069,490439904563310,543216462696559,490441517404272,486042931925105,490440980271218,490440978436211,481642737930356,34536448719079703908469,244119770468470,230925091967095,244119231500408,512434434576505,525629111111802,543221297156219,512434432610428,525628574109821,508035312357502,543222907768959,525628572143744,244120844341377,239722258862210,244120305373315,521231599505540,525629647851653,525629646016646,516831405510791,31947657352,33021399177,31409672330,31408623755,33021464716,31947067533,31946543246,31945494671,33020809360,33020285073,33019236498,26576785555,22281818260,66311590037,67385331862,65774129303,65773605016,67385397401,66311000218,66310475931,67384742045,67384217758,67383169183,60941766816,56645750945,302267762492004626020765858,274910391472291,266113224183972,266113223659685,266113222611110,274909317206183,274909316681896,274909315633321,257312835670186,257312834621611,257308539654316,556419732115629,547622564827310,547622564303023,547622563254448,556418657849521,556418657325234,556418656276659,538822176313524,538822175264949,538817880297654,279308438048951,266113761120440,266113760596153,266113759547578,279307900653755,279307900129468,560817778692285,547623101239487,547623100190912,560817240772801,560817239724226,543220758712515,543216463745220,279309511921861,274910928015558,274910927491271,560818852565192,556420268658889,556420268134602,556420267086027,560818313597132,552017925607629,552013630640334,30507002302834934255472677865918673,25962752060549764190503218990452947,18986355933254229854498149997875414,3723878398533908715133967536344,33649887875507965694170,33946116849130403926237,295012731564574974149791967,218841106616742743149580514,295005647204103767823323365,3367337155829698736959615799531,1851340786573205404646491160354512563736812,311907879299243541086212334,23909610725211147210991,2416152817,4026765555,6174249204,10469216501,36780085495,38390698233,40538181883,44833149181,3490025727,7248122113,11543089411,37853958405,38390829319,41612054793,45907022091,120960507810060,116561923903757,116561923379470,402469848453391,411265941475600,398071264022801,411266478346514,402469311058195,402469310533908,411265404080405,411265403556118,391704363136410020340699415,391706724319651455163306264,31289353326164871090457,394124871286943072905269530,33945864629959086248219,472847183614236,481643276636445,468448598135070,472846644646175,481642737668384,226526510551329,235322603573538,222127925072163,508035851194660,516831944216869,503637265715494,516832481087783,508035312226600,516831405248809,25962752060549764190503219527389483,25962752079892577304348280902127917,101210296623,1677082984009473337116014682266613420593460,257527913381994995692802358,2079965361398734984301899256120,276870726549865660946780474,19797899952565706490440786109403453,111947714878,86177911104,102820909378,110876397891,3050432971794649084212494340424,139587144321126226558567657786004550357399794487625,1399406601705811616492400286812954677154125,20203726429766389912307142815322451,295012141304800008190693716,114094936405,461828554846805744978694487,3783299521305050677263940030808,461828554846755158853521753,473913975381508598435877210,494455678061052546466845020,2416735834053376898483818205534,4169536812676609600694601388384,117296390357397353511685126152612004619517305622888,113021456745,116241895786,102822875499,116243075436,301056917940763964056211822,24989077512599129068293972283920751,3793203039553154290014651683184,291385511383846930658562420,228513546299462681098326390,461828554846805749273661816,295010370147117758516138362,85080409585223917500413821525277938043,278084965896596592349352317,19797493857452180194914308276294015,31288614639056880046465,3060342529211794655077981491586,113023684995,110874038660,28042366043830084112774,102284431751,696981374102783336584288512231770890441097,30551231273664879989132,110337495437,478750269027835068952154510,3819501137640591760,3070237586602510439716137669009,696981373615926277934134157719443315626386,308304126367774272855937428,113022505365,3783299521305122794240196153750,105505984921,470277161668759962972721562,67797605706495997883648211980384342430,301055294375075096216506785,17039446328262478590200378983655940997654909346,302266286590364541470970276,4549880197891332220594522149683449109445480869,24015571433298488652639064568369575,105505788328,3723877189608053071708579172778,461828407236833154376339883,3763492480381354750471275680172,111948763567,301056475002715806500065714,301058541308290038167736755,111950074292,4129922732009881355041239863733,102284038582,3525797111177821447951515521463,37634727005355653271992,203122561411852428332896697,295012731672674566863458746,101211345339,3179184781248341435960600039869,302259054529800367040696768,34536232493505190302146,3050428136091370625695795515843,2436495720376259463441191571908,36749283289814641971656,302259202175839138057359818,308303240906033336071000523,114094805452,101209903565,696981374102783336584288512231770889916879,3763492480381408740881655828944,302266581756288516842918353,3525793483219698919142050632146,25962752060549764298607202233389524,36602664210315653419478,101212262871,29856974740725743986936139547644376,3723878398533908730519077163482,30830530399284500837764638853992923,5397395638355251557166957296275062692178432476,2357267558304590876233798455773,308312391481982579375968734,356638134624984820550341088,301058836456188620449812962,84416119848346442007584596206913098215,20203330220038257443828897170887146,4594126867935236590,70456386216624323759461067773664432626,3729391757939380723,30551177281039104840180,37192671763904290755062,139587144321126225908995719267816375785411184464376,111946928633,86177124858,372358007887384040822149628,43204940494870398008804077117526118910,2198811232685478125122112393727]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 457889562288481692266460839180169300323330244017007426818559207152546109817787563627167909044300252391929238671992413950826016627915408128349562107092343950469789192931478042474195402749768802417437408066796698974193690987318822319151658604670671315012002633227157647126700595170323300009531704712996696961648290051214476960097607023438824308180859553063561001046005596308519889877925388200767749313675978423118219187297489747051832402029382123931444471280834327442195889212965139243769761263017094645130196273181877534138050358739326037170782968677782357833655140574166319267705073605937617973338830610287530076494799504558073897579131706111351412265599946917045874726218334740480165519325991784183052554089675549751078037310695687660591468269195645391990886999845287034643832253342161601152651584499661103672729080774793893974347631027067221233356462488215548353788913688800594621736576670492948609058877294050826231893535526839114802727013028194247514096375471519968757514170829754514157316875865541092089906228782097543201400382505579424916421217779135374111230602650574508729544422405162467619468224289174170654228268731950778507131055624096778961115030582002567644137713789683968763945777648839517279971759295867114646905100711319588905703390080195595678708565162156012679686803924413392915739251886252726629015346154300983868732693586960433504711418636225030450785044637970032666211552934735336700552494996339599126684565958912286723934875492222813604896423955433844623271900564392322332835433673002995183821740962629549499491049724963736940049361699479378571204314066178296034944146522417874301292002795826076207036987638456496190593903454982463940046939417632331176574133935850942799269076635566138214674709699934554484683295092614472641282460404929281442427459353597515023619099176004361166568664483332594034550787708968755793904579580130209592056476914404564431664185797099904200761335461434302887604180674227830798426600840492833186775415157445775334863759421894101004927756121504333301835791378282863522583056761500636146910290495351039212354674845153357563297322441017053836804304614487311484414974023942156106617473770583685287222036280237519457931197841006597679248711855423006941746154710034317130001756187708445280136742793061630622487244619931803548902852601829402473660008584996147259739398420985776893987640167670054125448571339701253620569914475870522573486288855400820512962431998870530241468881657261253751950213865430326374680825612996872453950074196000634716131044514791403882359343712613190492020383194228754547236378626818890075756715409585180163499182351970135418884647780093032618628847474239528191683570749930889877275606466218668430126742628530383875668427090572802531409120792312246769966343989230574284943308330278050229545661526049270258521566782632100691294021074265491375040943319103772167999578204133278993708423309491885453227998814893194092322862076958740240407434407354776663361213550145647788075387000424083611431004288534238908597472114139303676850335052139932038887107158324608934018931709082103320628901211167007609517425661606226144298226097556972160952584138125724452531906120639320963121234822880560317973346724580432615578746017269319981998307740145866117149430157459347274206986789146990817716445848837475624171886629521485476723886180372189097054773262892772353762304103829771489363128898220088558458993326205606014934135293701915777664345747200746451108461357962282676034573055765630478966237642922379653559474968798582195161807366176450803594400928557154692945072998657556243116579099620832246266333668587740431372493605261548443753154627934867113354928276510026280441600267166542308135391042206995272779107650777488793507502817342843388085575732416455283072285549727439879793552775865253122364430702411189781760000335294731742101781754683214234541776532360717494928762322036813355778448769291374466637515015104154596093032267831620886646784714220215965440565598459745927770714540204513399639231496190939301956937100150620546634947263219861649049279958624123113802118077735888137170176743448400226892978560132050031472213888330639084748545242732820763540051748758669252680992824963100229655857792365938092683800298770619968847225467358880458061223282636929386917109665864738307526733478168771916149707903331466996834253819318566507618104058736279554)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115170382342,461828554846790351815905802,3367340786149004507199608328715,3050356800613450062417428124172,3050356800613450082208637424141,37635916008439206875749,9233423276273721486362407579367302077497348715,30830520495764186554687255288386214,1938453072505124126963317885601132298506920,30506011840789780536677421177148074,479948568225676996370371244,3733781910583041524623105069766,2050258428561528295862832075486,24989077512599129068293976579412704,250275244286140389312664289,479958604479581744309408483,70457359891139638563532955323616924390,6179767392095498281782739885227378053331630471872087233279,250275687007998150288773888,110873776897,696975387951878086046353748768250269406001,6302292206480938059113691763823959231708716167885623825252,115168023397,571733533401487125740041675792066562626410,3733781910583005487027845075819,3050424501049680358194627777389,3773381483992360453135567295342,504130922225378620865123184,1938453072505124126963317885607733932200817,30830530399284500837764636974945141,10304662541229516724192954207572860,37635861965243678430079,302259497341767518455141248,30506011848043778176258149627237249,22716853402797709424417319644861315,3783299521304960605267365434245,305895130246645672203162502,295005647204108173386584967,114097165192,115168154505,2047375332365407694500056957029573159162762,253228318989209752806616308309103350672,30550618575183384318865,170826487932866646448912296939348595618,162182611182995848522690781414440604607,121359437716764128900807761723627636100027396877066821069350019769104438778349385350779892,1823218837958381336393082445704074324450614145258386312844046802590089883373147135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 150637321724784518433027339142289731439192145415368730444939468598126238445037214509891794126893068409664526848518656500799768123747453315738303257951104434870890825594277883269529040167752722406876330535303259909297581754915463613200273894948469968730022000080480295720819621559641729947323905299364373717898490522838224078308250693504351393229519615078709395780414233357583310543994584005304555164053051761906518430054129411708852081832298265129500519650487611919749969623812738986293504066641789948880570417854334155597986580967814817260646394316957696632928027259573497376245210578882815003085181567238738983270030354935047178647583018341039501560684397994422347030772950623774118338519943462296740022367168946677571032997943138159618130435978269883354173568756002929168987446299690131239587406761074814825616612682642150573860821467021391815942983129319714041718695629903293334308406209171068248805171449727343163952646802805594044583959084945454474433715044550458923873860021000701524483195272689907632364826969408349286456545961026912461789793644797327625383800047965651782137863515145604981922394569138679456272430383525789636364892980118883850624089575235627305433264507743891803865219240122768288939180873443234691687230913967609411469754621358850804596704280330068403398888200007577048604824311316580550288227927501284166616149511706416628140855876330494119261274128301426017114537759175199167831359121436468434745297513202909164870517080640885653766847542622954108664979779692201038598527478126302074859250958406999563141692368562405248507692616970266094180306644424461924553512382158503348287589421104440448527428379500347123210374769758077527601220102043423632285423712709445279180598611705510428411890934820207240637564178784164673871176998571743013709588584879595788725819047837354114420692238362351692564071752682099392289627235089624609425820689914346842874136491813458300118545936951129461386713771541506944237025384705429074071747588484605073588275902419731540060451214917700335485241814534865446974173972852617729245339814702084963531369648478079279025841780535795664516056645170433111608534537092377822041567268480939242550960391816686429705258374546489895673064191977404278712136944043248192728428133541246699984727622188701788681789283542296758792476538123161118631325352277443605277316584750750426142719712197217748981787888426849519735286154934471673223087302332688393865144645044519059426881911153708069011350188341438346409355467260170637643437622277784561981298736033621891223714959480649461308587998558421324973131418059159262536358948383064927224516809614937782459045319495300324414755216173662911615458402259298756522863498206914866115319149378155628327059569484177557418352817762853157949265559223488606861566359942952566142734162865778398240964450027894490585035180609871140698273213572558048963669166494791372749443150809640426828341276920574584359337638226923532011235342246383574334137668171243096938038774794445076483988343500486221178982478103840733)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696978715322273227601225813210044405650466,6302352069587824716044603558315770320592680557726326494246,195868859424670205243167783,27585315141253940271372237661836333,3723878398533908723922275439665,3723878398533908688737902826548,459410555597551108461859898,3763492480676610742045980365883,102283252796,2436495720376259463445486867517,115169989694,19797682029174297879332137772880962,25962752021863695313052498836362308,30550618548785440789573,93912720901233392231448558290050605615934116107393,102821303426,3763492480381408725488492254340,31289353326164871648389,2069166696128345225447508863902661367043209,30506011840789780536712618435155082,111947453579,162184964378319173067663356096038966412,113021064333,86177518734,3763492480381408776077034001551,2476177510334501825987165656263,93910713752494433019684005580278597450508231152843,305885979562621034839184589,30506011840789485172599460515845326,113020540113,86176994514,5068892916509636614637823727281165632754225195295359844238105454089429,110873253078,93912587096762200885450432246527318026845104280791,295005647186089369313842392,302259497341767517918794969,51628377755491844491034602733844538144535154106181166071977191,769334105749131947337215311614874754202956456915277035,305885979634683029876970732,461828554846790343225611503,249922448552422044946299815446302037239,37339633152170875229442,769322779111442632839599183539819631594343127473100043,696967412583903376551116235834102146798861,51627960871805937168822460712911984428257302210049465182885139,35450834008262806259358119446771150304833646331803847146951674705762096420,372366714822651027402134821,372367305118461386107786534,769322779111442632839599163718265547224616679962482002,28382771648457491020636582348247912980621710231873050431640478065062483293,6302292206480938048221997403984228615817784686317581800886,30551267199079620580791,51628377755491844491034602733844538154212906631377892637316573,51628966284668658851838150611891972718601051653267601514468850,1541611570098864495374079816458330984501009243139847533069277231764029503813195263]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2963389668479683299926725035729958666209049782324516274167337654397133695020979375795708496402990329154636214834193611220669182479574493212117620049517732984607698722961359900375669115232023090133896560953128261755271378699233748744732831305876127424638965473803271642359264272556859695681784968303288857957649373322145272122284110305551250998858361128228695117787159994359141775812574680961849932439320228538411405987754768751440322399518549348656947448631046125243825770606424648972806480238311048347419393982919906755898524707610454826650091566200285301939321036133547765283828053544127369670443196271890005550149795527404824531094683370320391315286890577626660197405365551807059003331352672517737435748297547293532549074090641124301896859835005619371089947195135793639715544931241094076412539403335233694516609480370114478122035591100667310264617420091161288004286855318112704166555104841758412040714584202217587783196926831962942842356885675361979208256613491940278462607323831454193305906272616984086516560437935841284262245148114062945375015390366025688776105100779622712150820817299229425470636761574822149730106622138607164893244077363897226230405134284616072771679702436186491640270633227618554647438475211244337449729946032999456958086703075290445509017641488021984963964659970652822437777699786764706946843903085425458815948318977895959624539446503825175627756067862063893078240751187787528634785512887910426709319356545522524762356570072727192890566951076889876393725431757166300932050889918686126823898537292705254937243763626328311264473936902524221980490104413966389229943232931752452613795943506203684389907426132897496594548779738750344991510199390603418683201407251288823004722034005051532218806258757234164853777516462418515576923175871459835229204238021319047590598976604142898232598180584567168219350765122257450576357585324199199491701783794085179775211609646215811846893713213546354159459284351989033982494370386614137667808901933888636230185534176733713529871288882275782093382431029927760760371782664801956081719876049921356697358544049791089213456606392269860333988778998343643561949263427628504570790961092325804781037369634758492048901473002171118620687014901183961827274245097447287416077266370011747856985563327395895614772730980442814172423421057720020733054765663863052573609331851434007563468829084771825310585992637733941653515432379793637596590560042500104815142636511666097377389171726479040886222476148154533059976272571653697024266432205497610580228439692560895690550029767358696452056178064329753113533635577030088600291000257823003634084167924506910079993416520183832718057542148774459148463216992062649671565124546136768959972063588623897396596619198500926038922677288227787788691680863226391547534899285232087931932822273945322074069870111602983471068134295304108353917370961411639106782158438963528223960130162864576857779997967535168805730745096420108328261189594936998808649867183300150798460188472876951610273875206962666499060391122296154717874808220169169749711771802783100880745477996979711086820328452)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5397335743342004957008384139956039195459458688,85080896313544063617944993504364599091,93911472059502274516552632289827337307689781204890,34831632655246777522076,3050424501049698372594478258078,111949289375,2466271563903663596975080740768,2416744296976998214634350712737,3733767407458171298338078070690,696981374102783355927101626065837685217188,287123632921345234632269049637967239079,189424401348636873194902144500269455277,3723878399124258614864468776880,32470161148251430590386,99063207859,30992789678531565876407676504610740,454574999821002989960435638,29856974723800339718409370964760503,36602447773617727248315,3783299521304906568672933287869,85080896283817780883480220993607145406,446112519191800172544726975,116241962944,114096773069,696981374021653712682104382214966485325782,1241488328519367976090263573743750290642903,2436495720376259463439580764120,23909826915584906827738,297423793991242611088889819,28337117550869238257629,302267467254038449236809695,85080409535713575534448343484636207072,36601258895891119216610,20284846164662158320711406885869541,23909718829193849739239,34684040540910610683881,23909772878986988361706,32321614270791040505836,232139437269527187454072813,4120019207563023184390914054126,25962752079892577412450068075026415,3169357424292756897250105366512,37191446441718822901746,37191554706249824999412,102822352886,3793203037191682791817545258999,32026394321216353146873,37486702611429177890811,459410703171527897864083453,162183666145628865762756640558666684415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1033296538012805328885765221403317626055943399493131142861219979559530503108112960785168847650831075307352247470040577503583516264903575520016766280137973297386228423991181990198256883610500971270572108725917354552231788209872743314860798115753441689454107187507974141042817245741888062735804696073700751172385657404411987389469292797603324312888074290678847225314973242331896723404242666034569766933756061619185588278509526980668840187172854354873809647510784663075002608446611177450263711048871585504012200241326406617146006750376321034717256637276095088425584667240596672439592076267005613063589460555809859264799307602735420521396705083349057801365266475363090056775304288676283617513129016820935509406949566113444219968869225482036096028020635530152068570960151827939991851027523393249068410307255161435758258267215035922357540434839130857888356636095882479245819218930186779635100020845539235377558262866662119651538734213558217566383494885571486485370526744047481734003077938928335805481247742156799046667159426447000402563723609376267760454178836252946901176809564494661649821474442396421298877231844622566872243256900051657646582890647725072238872242847306489600697110453548179988045381283006423148444031975566637812792651597253712526537117486231234142799646327384075192025333866823721899975902946550248641455420357507979328381193313145589448423972919986807525002548737953149009354604679580309449908871524616872750320735028083491844455053756722239041841667105413497980203660814869026861854278500120930168807644860386918205344625577323084480339657635342983863591206051943035430211346305221864375004696429936132898202608440099285484209703011140575235270751299116676290018681562771080292624791030175754896039735068334932015030944344009976115028020825661879542404289239586956232792957511547605541676443329403964009738828405706182567742261680910677434930621371926894468649893909736282295764642297455688228220921974891965416079157741079451858514150529152436227005311380878793192208437739020205745871846053763229924493848203734494179217946423262404299385219083034514202705560005454393817623906016680957359956773473496636739366606663982764265509334889203861916801002458687113826319067135817383237519674689497213961709332004915648564423553505335910235033807804871118165100213812316656245848575758301631009372037080916841255264896731329553070149969191149431022627159139896481950977460242873212377585586484906193819433524225068601861281886166542247441138037440527405386394466957077597148820928824395836028994037006078425078203758648304030592585357734682179805131735222202124732687688199733228017266017122568913321964741075905284860916024248034474538775190501905043135137764648551281212267713839165622777776049387773346338342987460830028703484135992169971018963641173672955601226039345669493632378893379411015175230577390953035470201463405707151083320222766140948064005681204852572813013636382576836341193483252435983721331884624589223480990437343980091274472040714524968149847204)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3723878398533872701722326571008,30506011840789780536690616122513409,85080734133502650030519274997690800132,696982702600552965531870325505077808175112,25962752094399687247816819125557258,422944692818431650386781478225810927426924860861405252586376173579,51629113404246429143383852196443673641518093890259705497294861,422942885233841153212249622257213297826554198304765124548589164558,51628524925955447460551420912516856534211016576115315700045839,51628770125240159304171615673998967816511738045804771133528080,51628377803391831108025525796496755217380367736264245556713489,422943085953962145693443995253866130304969221532581032486673750034,422944692892006404683719537215958471467571743735574815279509051411,51629113404246429143503634912994500561499283180155774271133716,422940876193436009812777322508302016329867535652243255618897877013,422944692818431650387718136749398240328938359493713479544562161687,3644650234838908650420291541017,30108185147923100735515,32173968282603196323868,33945143970446965807133,34535439789602838222878,29517817271173190391839,31583672463447323908128,29517817253581004347425,340930363831959589640280098,442485446296811935570008099,360275538129070279925766180,324003335781555780356020261,355439244482743809409620006,3464762926983458044621898055662232734129910612649486692325665493391400,253902021312832249476519977,3723878398533908715125376587819,3763492480381408787059264886828,35049271596843900279592537636476973,493256788495342665231177774,493257378863210619048630319,4278463442890525758129441544240,4209138803052015969734732486706,113023031347,475112864947218479671547957,475123491568991181428037687,109799381049,51628623005671524557481648337889782971120329692630066635642938,51628623005671524557481648337889782971119149101009349224339515,51628623005671524557481648337889782971117083065673093754558524,51628623005671524557481648337889782979582958003885060534999101,51628623005671524557481648337889812696188529951084803987511358,422941679760558807838217048022160174114622298638176377741168252992,422945697252789027237031233329792341627558287691755361299298949185,51628623005671524557481648337889782971114131298318356307155011,422941679662461129174889663183993102099414114064566661991612815428,51628623005671524557481648337889782971114131298294164903303237,30255578934535570724934,34682797512225863112775,6302292201000083878995072090783563131139342176786033580106,32470161148247404025932,454574852247070182097590350,3464762926983629699092271867643998321740567049292100475733630229321809,1198451700629332496592531134549,2505885652097600298778958633047,295012731564541987458783320,422939670205175293024072749613248247624347643832603195455718201436,24795342688717003561058,51628524925955447460551420912516856547512447218833209502898275,4288455219806740665758913665125,2476177510334501907366596384870,2416735833167861145145346496615,1904774467147267803964112144543202772771399679302358619177645496175977395649943659,2525695107773648276458404780140,51628623005666408766505880163914414322537839609475304896501869,422943086052041860309039288150388585027721296948822906864265500783,167502525477800362327216208234809530482,302267467019816075650635892,2416739461273719753907621894267,80271874172,308312391481982578569746557,2436525944407211570107343935614,264782796933714012697237632,411048357058066173695498370,2198811229143595156785464645764,28337333651061303842949,277154422952952319775224271699651991689,250569863037254002317148130494045100170,37191446432920582396045,10170294133399294109311005329875657360950991018,277153449070441320806481346283101100205,279811905220486822755186768686405523631,2971262836539134610507591456944,102285613234,277153449228916991009379161167478528181,31583672470044662274230,460609592719251970575702200,24989077562165678022353925388540090,4159633292952730481638818846907,2436545287220307378776486647996,279289906678997778231400638,51628377803392927234253523973685407981004904948528987506120895,28337567983399742740673,23041728506159402222755218484009154,297423793973217209137469635,32173968282603196487876,5174273840196140618334971227265175119138003141,3060299007143878265346250643655,61149356139072222536005628373580257480,24795162489736195119305,33649887725956128479437,4090308651047897095818109196494,3060328028448395935792596392144,307098446130145141824723153,26043881727984345999176293940336855,19148892559436573398894741836929240,3050424501049698372588841572573,2268127411667122595333709863134,3763492480381246525530747345119,26043881727981984815934859117730021,4040787420632753455921579235560,1125473186273193690495435806302118689965776031868655852,2069121502376488532258625379062502541662447,51628377803391830126765511812122626729059115398676643537393904,256320610767585522104310002,295012731672674566862412019,32911838036754411624693,295010370201160965587343606,75529227005228871135702049142757231277619619600500240580483320,232515751690299296517953490306327098257109757777421772099626793303745167268089,265995560126495510560413946,1388516896887678726222996641882120607734015,1350403942564537833399225782042702287706368,37487080986365644445954,20446570584895805610716864543856901,1350403944430539332438731522341208832809224,24096770406033785638477357816879373,696978714185903634628921937929201616296206,6302361055265801680877818334616434102154761566065517828368,25962752096817538851017280992876818,277154422952952319775224271699652516116,1372184672503439754331684607323863545420056,914746799889189085788320324952080806713625,25714123101295973877070237177899863084182332897270429345061166,295010370201167567220513071,19797899952564673418709661704132913,1372184672503469469728330842999769879419186,696978715322273238481558189741706977777972,28042438110221288937782,3060342529211758617482721499448,1747775316915128980677936634074284507208009,168822178809387606603971444087015479627,696981373615926269470915442552304879704399,232514868293736730234502687092100647079795717182558741312265744682266840701264,295009779833293012843764049,3763492480381156550297638574418,85080734113695610434880810926968805717,85080734133492979066594167933251492187,2416720116099134423836301367644,85080734113695610434880810926969330015,259947093583189105867266401,2476177510334664067738701994338,2436561009897618968197820127587,2931643911904662260353253775716,24015403004543931401038843736168805,29856974740725743986936139279145318,502932032605588156948683112,31288488311733822855530,24016026984352613386135953000929643,28883300220580402643788181124979052,1361292982525234388692270779564035243088239,691536856231969060364920366684918390987122,307098446706524521676904820,307090477604956506113710454,305895130084535885419649400,23024275005885666859386,4143813095423580539,461828407020607583086942588,3763492480676610735434146158973,3050424501049698372593137064319,24988522910625383073479552463051136,51628377803391830974221054605313016368166058100374076520831361,168167626293139806569753700024512584066,4050661917871631396599383660932,3050424501049698372587767830917,1065681701128784267321395332142932783121537472054204816,388084079850297963568535953,3773395991840137655824617052562,24989077562165678022353925388409235,422945496385533495959774431996281538851544237963751387089539078550,3763488853161210035830299433368,422944693088177806535966325842532815528960931029270444318402189722,10304662541230549831941871387679134,31288920883831541242272,24340010752750362402902629859858850,51629064445204680723778459661201864297289297376390905339484580,493260478438632557954406822,32617663014660034664871,67798741600669224645452894423341996457,3723877189608053051911195859371,2227012519653604516969650643044061765900716,20284568800803837126079475362961839,30506011840789780536712614946052528,422942885233841154308375850255390486479317822841977389290538572209,36602447894566155884980,28336937211149866539446,24989127097901136677734560738089399,374183153098463745821511475211967241250153042697918907,3773352469772257303688146196924,19797493857452180447155474391046592,3763491271455481086042254514627,2337507670653596803153755773381,3050435381382074904257051630022,36749337333015270103495,170823972399068558044565228824653502924,305895129976429699126925773,3763492480381156539303864474062,51628377710592687136694959472628193397722848228922065586887119,44214974365898902536844484252674918008472383723985,696978714185903634628921937937998514690515,95497597343546426991567725496068504267046629968056160355530174467735794001507404730997247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2052489194462191984397404955722400482421872755408669859995398710438978105447612878096281984050357265113867086982659032818646554441285347251337205363522138913937115272837392072818315593133378547547116915512673536352912644590335639353743292389750297625378090083737655144062646957312882593956203009969082421368318045803406849146392876760923450123082012056133516781697225740193188545156197870349690368141520604489491618714210590391475729357805816245729667090400742352459687165037432148250663443329730004488765918417658778791343956221043939958498147886010869176912304343421866038304240565032289007314558647506136164866214605728195193122345247488239367384671491239300035894108723348528339219870377130789969350334887432850082412669240262001683739678418715902517781913148419228061740090080638383473572908691805193180532490634007044817912536502327763596255148977871844599930372459802251777617427642938606369719191669277281642607745476542782827316316420978107930234265505171139784450686552876532578068382263981188876679080841365279118626755500901710303114802184075831359289315826168846985478335627043142869268880456738031559875287946606183262737897715114080843433465773106471057146451143438086452078690760296218613077442989878281366343954256677506065834516783972955268822473524762302671490081845481406524819085264026452795659244857261351107854740028035759698742662497542616812629616555469438536673608043580032677444791195404313261402562427451436798118930561950122326732248279056969341053904111780414146161794037017245323003271371759663738853003393415475804230385623537195379655326999227509415247359692902454374905674982923090492871138626495497021507819824452315817207271074173190838332314772005659771007478963446051641968902589353164144826804960647026253634054120937778545093620056587085716529927050757068252662551567907289200877322475327121571172151417853333936748493883854192816100727595530843649833296153441929495759769558909189848207672451462616401321249669642253937677492882754803842010393744947034524724852974669064103319169263278985416510863332075051643915730847198635386476168544639416386060172635531345555075737083401384097359742495592477238628979525369287551983120789994613563272476921308866555359610126454561509029325940748886962058538890322751027052755680682736558159725460549958301466907499151822158056790472070028269618625536838657517944943283928223726359930488917643923457806128024622641391343711961520341788811183533124686231661181090747918311171801248165049168447139759280260914279923227951675083333711678088740328057358171317699364537315539741254080422534777860369776340190419568989379791142437968235075590018016225980732825425972502654399701999771276967614242835028515220018192986421813474660848869062503081011879299450499698180237323185821777858748187827455464704517410951664069514216600199383512698140823505105997149182032873005186595045252664523354350038887066521639755897974633044424978542353496614119696452273856501973938188336815001680112706825834011537337254994033095658691065347188929723058312182916062590419572999657048289565479352165854552121742092695323089484840675262771634753893997416973531046833562837812201156524358852729782794256017566130665849034439347388446972528871999764391827370287844189136861476361560155989679254676593367702281746881968967625586401578146313111905573256523162547685734767560123093411037829744812053495051901186026001482903488605981558253913270757539067962935242299197042216235296913606382960825294819810871945971764479515379893004690025106754268380059261835010546063599409854374321644837819230885166945620622419431587126956958337483415849222432251217118904263096015955925601054377515310894542216871888848680910448925532157121674702467787569483404295118920089470646)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2416735833167915194939288623667,3464769506390290398904299960618725582232507065297973587340784804174506,1747775317402065271117677949745274446715570,85075865751010491825319086883372407489,4120019202840080170391631829699,3050406367162404153156858976966,232516304045719527008376365061504180454540216150677462905024943475878314547911,127827189972884206174803080743024868006293071760950531627764923630659274732405819574753998,232516304045701425855496849844293942192726959556094444354991389526007548910294,51629088884306447358002357201472288368400137028547195674958694,6302379014197564374756147119320347699006822236137108413287,3050387024349290319090063154025,203121970107112593835694954,34536394557122156010347,43204940494870398008804077116720978797,25962742118343085810029934066703215,46407003683759555127834751856505189446546931751798,166173459731331928607828339608989145977,2476144864466783296991169682298,2436525944407193544708613970811,297423794045288006176938877,2476169039441184532649277725568,10225109599637741990550980380364518357369782053277582629775,238184952586128548187151248,1904773562521530197510932741273675879531590746676148189788450810595216094888631186,3464771155711644358245379426375568396607629735166020923658894184979348,25962742176372263129407868882033558,2099763938661282206735015779224,5665004573425161177170812983153790784528587678,31584627239762734586783,5591118480296436073353715784167631642515120747312910703531,2416744297419774144188357188528,4961216046645559013333707061500437705383795203728139156757246922333111,2080010538117978362873132813987379904912313,31288416254140858670010,212689137054669062898731228599512734654,1742349410751848982613941795084935494015935,37487243005995965782977,1747775317402094981678325524848309846383555,127827250703520979497259561872281248668692520169467879284747772930254364154160597580553159,1143432118660335652317537321315960001289721885915782090,2466202654393805274084086127564,1034938621723096909346183563866428439250290583196199027232036875561854472047365289596234406883,1904774467699515366305575808319436864334105459265459059491490941551060456983403502,1164662752506909693032733869286629086527810919271863770495671997928836112040270428861452808982288517572076117317629725733313028451655504364182527]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 35319853050308975594667605623295201459061140661062788762521197278443685305434153627532883372206413514336434670285774137937309628314149233520924964321458884337425783495548525960382406027326091106520848861172833853895255378119437894824521875095001147823575333066495836965035228213026709015173514688407031812667044965169455054702253033719037498201158462410505879959064907077428022231806142158686614900335198378162300111196007972540470024029631912426215113076163799446063451926909894289886204132113025527939983652189524040957152421127706709222481144810283102919274181187233664330857385542000979114963466426005941622250172001410271038738151306622492471067850056710342997086118594119138268303050110814196622261661979333922301488773684634029601776067089758508002638729537700368817830795301643971255012730649758251493506726624786653900971731263128720811165566408615442368865227081736930946633721656328490645356108591363052993527415146735071354113319912703087658372506686577764504567019044436786296080189667736891510229053573688801428132462013446029449243056872670817633140799379719724812167387515257642444313623838671524152539076891286371683133959769296379377328194966940707019469126707714076469816664781635806103105842482302716367254824217107143387436460789222706590223163314050034162564537975063942798684821096313381523166012945774183983643458094097402255146404594775458752614439699166463800631871809876804075015606415729559541550180360480193135934823949704783235160395554799887896921647820671460472609160254594766471567602642649436187257931788114523258011963903614292902843499818153233899279087362651207932561555648406627949076261023317648406937010930738793564629246957819201494968377620732643075616786356056856727779768031658328618244872368595182223052274391865694576963247833327133476102439828484572853372680146172624606531738145673257611116905035806557699024317540874473811644053736856345571826618145553368934912961807397668669429201147073724658459700905886649439029421145824068918693349093820081022844370835345659217230327354759655818008809947558286670284197782877605219990632244757723228119242113801513465846596009879895784622417956524917930296383048790837198724105243086404567210782625531702343336275586654429205870537137046680049644683125428372009913172521858000160919268853560935033866741314858802896197291276233666229156671605912264487508465987895032841065951732203348962466518577883308254422274256967526613343631921104795197168335704500603488239904053762430401162149325821506858462046981249933283969335471366850527143553018269001441612023012480029760345929939804060640331650857015587313618722716030775684239287143981132183232080477583044461230645950495854588245876647782225003983635146982508214879158362824116873066900069537650513296496822985251409881441813799480122329356794205673939938994929081223085071563904149169400952149848365517792919627886924137740030036363442530108575285066042785273099373361316386191052662818415212940540825846424)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [232516856279795311713747756396649287913384977022952759095189394168459042102483,25680714304861597834455,232516856279795309503423298843417334880337313556037779443932914110438262840694,147223281882311071128923104429298290028183161795554521517834814891614272695791769171041658,232514868320686802066356962322084045555818852508935276169739421328883838262651,145070451550540935770663145589821354531382525894014,73922288966953267626636265397492927681537151978423539728588166,605617193194037965494837287777488753258536065623514816081074199947,15178923953823821523875899905277481074304681579022177310479929664983074470138221600218,316484943460251462517604410355158842554221714317868185176184717735714461929409444230421045852985875019972177673461235,640283392800039662156638606183375069154741318637625032113003594235614497553914065116704257657899219191155993402172209765879599967880967694538474693062761983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 274478539721577950094370077382760594509660714405764002630404555173529273006152766301185509923695998884443412102644797895477729960537994245212327456546529344503433094859741387170376346470423436868250110751124707448715461523097659690405686653793124219742482108627460514251306333702531619198459230266850124716239510844387041849968618503175814012227023022140866408428673877472818342424225972772136152758204564783166732493748317569172386831052302547153866051067451089457338766448656852943051016522217040185612938513612000857429748124791530466904152326379497458889406494759913186605115228446962860696349833824212624352540939284524510918044174740297465968602548070781923409450339072117661189874358249374843063062340452138279123265005780262043959882232002469590633784100897076282817827824842733433471110914489619197568724475301406760588318494465226218358925424660723658097491110352743521748229728039905326787778333989269359662627855287430750587003924936382125461502167472213524023598416673371147197534572699194382981917541761319096183097118124943794404211031543935288492348868320978230320550146746342310124970843390345153674768666882124117494477440911859004454968492077152294381092023154401492666454791867528218273104007877521454933925170707839317738277183509514968112315930943946614226281305919799636079091732515640215534417240848600518093484475888553035193751826496385204214493161671935693948980049161794766260676121816467113750573970000413418864353271649707805359540451457544320880140821265198697575996501241217078240359272391284557213149013502742674005993059400599486110856371181129840078496644264252778039492833474433640393890523032541258756785642639892705460067455807448514116039289295518365182438055566725139132944302840653361295237496247037167622543997070456248040297566404130019337121486530262109201088152453798477561235028916721844267316393916213343659368788267120143547911188336677234682820518350786540136127071036526873722894819094371705571954263729823767009475450217763735737816388707031208173891720047188670709953158703124587132622423906333486852411366257347223938896632022955692428345424138310469434349083188846643727990210901637474966118203845951860009663030853075809417150836529100313257978528025777878436037965342249988803777673803090427430072248708973946827232050580689846437767671865282605274416160809395423779435288243235827968282853020296982029388795949356181369699160952244058307461811550361884558028387570770857446161465211495464867879678828458015362102958534389625820746461037423648834279956705851261776122901056216497673086305896043822266665286279768075694799080938041332033613582294572625663491673972279576012570180596126114498536778073255972401937682004392391214357502622893947280786213302698553510451219129058418872998033420666104928948740204)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28383405307592200867117101909596842636759925575035856858671258626365202117,302267762492004611255803590,4413800345921789643,36749301299813494136525,10385831803406085208803622436249294,3723878398533872664338930376400,3050512758685062296699623055058,232138552528373193413140179,3464771152497572095330197863127356534509424685370066420798085494382341,1904773562742534380062160198540547870460753844912975327037500554095653757348388617,297422908529501671079780106,422945697007550820178377801032253589840318926373958910644866948992,1248238598009453573323797126425029501496642049420173216,422945697007550820178422424310691587383965772333302723320162459636,10884026937243897532069148304843139424945577977,1699015831756313212256955560755178580674299529433495554667151860373820804809841004811611873279]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 379815597912250599432804152605894521653821337280040425361806103024041381709742455838897475961640517397951445285958423546767833884989867950894014106388383318035065380575743372598839927242187078978958080979200951584917494507009484929827181985692333357707621780544012124697248019958225679777829053211424727507805090022302748981919774535812301315610797084905301599976643994632287040044554172130309106119662891429205224710182843215890216078840822487460701528188835623287048390352515086582572826630376855822544957813058217392017184379264267624892723890753469515120594286926193460325522415369214862309038693924871070556137477243435057650464938759032517327805743508045811997753119206219696285772517476289474694467090220668035873466506145009968318400884139117234368990391447491350579070925508124061551856258532572427114536453750441443612220739320967217458753065798838327280505730050518686504119071718390355277451849389270130597487434984280225716231986624172291868797974433684820014436886840128451809236470223843517908036120080828699443504384330091106435679965662597575706908725313805303930847823134217478928032520684268245646346649756515229084266261796969392733298527312381489005907738158832321489230077007762547619164613329597592800398097671638382494268332374927249943706979913592081394977352652837774237436313847654757571049133981590993655929534598460549084234332398756580836448605114224582312479920845210716787939293056331138974987302560438669849386244726031672876208539118124717789312451128331377869603992173353189354843175581797688102938421730071550037104114623351416542491491419084936474065117796375314290033941258453848629541980534658496797242205269156209753563219701218901079055720101668063249024883927780129778070856963366596771570720317128891874864163372030172594168710031019757721268599848230893317939467285036682424242690880277692234773214251263920745786422569268070230547331470189493175514818263844503305778298188875334361322831391745507649590122887149737347834717281254991654714662416218471639474427555796504980352243374044365832293464359483556396601747299289116579066968291760333925411232989611675261537692646030567317037248635946982552614984661037064996090569006498902326653953230717358726766146439551343925033885905186825446488043583950099489361702155057871136344938272313632144170671329120951104962309896968267015173088618545189465809395533920714472476869748994825124687661174559483181357977854834637038659797486128047295576903045987241818326751537645336459889687833343174367618988136497940390738310047024074629448469581484730819739076004753641995794030992816385476179304329955092586029640458878490076236403973050334747657364904371804958457299373422874575366235427900137557341047438794511055291359182967197997288566591345656289037140433326251361193198458714756540453756303757835137672972840869170020)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723878398533602450560311926815,25962752079892577376412470936084573,51629113404242043478805883915069929148488296230995440763838807,2525695103493445145635467239768,33832128924828120125821589575049561,277153205770623905612335743204943077723,3169263123504034417097611059549,232516304018746415702067309314801637427994912803962820834637567813429482660193,13630789516704225927292148277977443,36601078573765005844845,30506011840789780536712614140748144,93912721124471917617041664241372417736063287992811,3723878398533818590357076353517,3723878398533872664346716021231,3050424500459348492647939056113,20284826335851861729320266833142258,37487243005998113792500,3882326258719940343936451813878,32616690140372225663480,32174977212080062177785,3050406367162404153155515982330,308303831273912289031692796,61149356139072222536005628373580423677,51628770170142969698828274727280715297652242969540232255807998,64475022316581490175499675575278936575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 84980212871824612724641697217325026429839555164100294474084153914988264413885531753706011267311615999142318663058309798870003721485594792922260829428990232308455042410426347131365827988939818703660643351893182002260172713631977122878177221427046550866568101942011176433979310452876131411832068957467299270909787472781533160553731242130911422123493497746205647810821001909154281582144828047654313759651519563681181136370203305592131919049446628146392888432103727875066099366303980685638913719619941175031408161676272604992802926069359538815923091756833093124394256934318693129620358219010363568104879962772049653637442205081816751848052846642234740004276650270070050902746123728745035639755120396561107767000027252425427014769103540157493582186656715031598220922106018328893945323339786760081830050773855115970301431310643982917234928796039587351759379723484128525866591228347112777805739588399359679847468151977726114978537207792951529997279299624301555179718963750315932080035476178885683575857324008939553698914675125130958260984596149707237487630504391854612641014719933267673065702539005659660532214370063294206147122785116661315993052074836550453863610279442050429571150961040063274720490302915041575100736330115203359594863248097557463250971161144521599188512085813700227052378780930637448627826787713160547946465637561501526886503381832312015976104167055737355051565704110727398175657956186007413455247050456969448714953262688435523551719429407540628898737727431844100508765027711477054036580981438959743987367386536852563085089747737858227050017204751315904948914964474824857177327622220374988787946898219719786571799797362302701400619566501752559868771705762120000305444463684424750351403826636625568605285467747168268270346004844577122016351321070362849958607652074477725655573994571895584118698899252659677496980344544824228200551424163913408027183081458554527155564368101564918108080535878641325441632348280561253613373786843958095692055933852958017397215924179469985533045303681123381671143467617102216872440383522534685077521075927253927553927899871630198784566878047346063904625208491706685911006609819866497647872517277427868869978656347124530617716687399085119689471451107012715151626890200764433267538791025191259777342836586595738582747140210760299895320337672198433487950604276290193621327313151224512083973234240655371868405530616646927326612633354773269544847817871123205334883787228319190971971756110702921614299927781096189224444695436806937682965258989128530452121072835705615106397887998972865992825700827924599158684382696962280651485111074667272006111759149817954411296684153191046618869304263435749982901864849136458978793987521045187567864341087192706359892324524566553126324718373045741436758196556444908085689498589987961310423218770973094711892814548764300362422820653230468010253181615690598527658205147435089521879690142915198682511569144354662678615513537568100091404701926440)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [33945143977044304175616,6302373027887393101596112504187715998215700248460193604099,3927605124642087428,37340443892473248227845,31436639006588096061960,37634745028553745965577,276876482798848542256013834,459410555597586292834476556,372357417537512892522471949,454574999820965605759787535,2268179400643084937144448983569,769330087377854624769170043889735975234896010952614419,3723878398533908750318340186645,20528274684314353165447461222392344,33832327020622881016240913838645785,20608176124192823071773857920721434,20284846158609854566378692655391260,169496691514600756586147933799960257053,213351479175056795790732156204454552096,37045548195469024043555,422945496459108248794452601093527096771625081433905201770929758769,85077488393296385530404268844738585140,1399409258295306464115063132277146830545464,2783043960411833435905317675577,4090308651047897095822405214778,3179184780067605673664686072384,2476177510334213606610425717314,34536502762275232358979,3763488851832612035582506213964,3763492480381246611295070233167,3763488851832612105955277447760,37634727007558166061656,25962752096817538851017276697387609,36601799341020408357473,32322569069099636367970,37488251812308200759913,275663424097700137112969837,307100808070002313457345135,37487243104964090765942,163512407106055497606972960848680133239,3464769506390388487599477563494726223074337060919105325815350747898489,85080896283817784868445319669868372603,3050424501049698372592063324800,279811905220486822755186775288039219846,232516966667292004450972276462872894786126881355773049501752151218607948735111,422945496385533495959774431996281538851544237963751362898135229079,1747775317402283200554601264791981019767457,3723878398533872686337485447863,3644650234838854561046080103097,3050387024349236269293706846907,2773169452988929417928004313810,28383337879747938171012323236740228466304497637569583463516468078735434452,1224270699053250563124238927267851973663553311140422359,3050356800613450073412544406232,295010370147117773816505050,41523494453648182267366526572986925550560000225625783133258847063996768988,4129870738606141918798341382877,305892768649057673128714974,3464771155711570783492544748206471151049709654328749164155923122791136,3723878398533530359980925166305,84415795567535306647334745246839349988,34481265074602114824066930897625829,38570632877203141200968662888336057456848382706671656840078055,149081731408691024651915047163471604442614832997097,144697226496698315897303992665322755383647035368170,143601100268700138708651229040785543118905085960939,149447106818023750381376783489444444146426569695980,145062601906031041626765728991295595087458772067053,149081731408691025625540047289094835308335237341934,82162260225513482789317162835848037722166845585830258174796527,38570632877203141379374627135037073773047131827641466220585712,5621464850725438445320060230105852310756157977342507492150190924767985,38570632877203141379401854377662388823735900937852307630138100,56377825827973983314677,1198462580961709028253224444663,308312980876996044913451769,38570632877206064694886948962846380632963073668890582182994683,1257883702847407272653900194564,85080896283817785163665322033730822917,23319494968659057615623,2466273990020326920764349260552,643803781651498107510304056073,31732093114755835896586,10385792160306032874743317551555342,145062601906031041626765728991295595111652054475542,31436620943808122168089,149081731408691025625639087329711957720709549433643,46773628212513748399704158986458145880950144901941,25962752060549764262578406019605303,696967412583883564673603673563082477544249,24795162366590892811076,422945898267164122033466712755650054946081909279317280992215343946,10385831793732464303987615941829451,30830530399284500387288126004831052,307103759549054094099129167,28558900523671824005078462306886482,696981372966463282975253967034955984937811,20203132144793169505549833758057300,2822658041669001642295201637205,1257898209219372878658545165142,16771543448383387963120854585989591598995612503,315970624530072081980647690372834323735338757895131169329600668504,3763492480381156550302202995545,297423793973223808626893658,1350403942564537838235371818387781276345179,162183666145628870042725544627421127517,28337225650434301666155,36601799376204780446572,151133585719689195734475629,372356974671531139325010798,308307963849053923833488239,372358007833314454061359984,422939670744652637717550337015362613630147081216434252104506712945,1257880076069948437562737533810,28383270470007238369005657657328783070886803065603249238280758182177842035,422945898267209031055957028148620656765648789846779745317628060532,3169280050826692272139925955445,10304702149267915897954249730958198,3464762924171316467160992100664831038901150148578345911686685590463351,10304583290099183026836451752190840,26043881727983312981501561618965369,10142165521884764038231549381878650,85080409446521439331226377345578443643,71786750255154611560057517348058440572,4708329208643630654629522397007343630856744031074289656701,691528878591938620259518656872487829775230,680645826567266807663659079811692598666111,422944692965572178783311771363111351281307820358513419650332009345,10385435594884369820824174739760003,38570632877206064694859713743879347044921653185092972903080839,307090182457185464495022985,301058835699517911549027211,307103759981399656179082128,4708329208642961594165265426960740823652706689735131866001,3464738239794538255280947216459342092970623750575880336059750854075283,4129870738606087869005743170452,17039446328262478748656704012184616179105309589,1285060426521840917223159052494453521687451,3723878398533872721526152504221,307100955878227854523048863,252573928227026243896456886648697660325,28337225564670246953895,275663424097671536925385641,307095495407766263199212462,165507384894864844945265952432606913461,304677643768475413676467126,307091952876231185323959224,1901701996479672130421101601721,1388519555343670300890445727959153225671610,37339579102378276299708,200059199197423565285722829818145579970,38570632877207891571982619234911535566008581034497179320230851,17039446328262478748656704012184616183400801221,23041778053987071111786897221493703,232516304018746415702018260479123995451458093444227930567164384478730944685006,5709671410667825758235521492866316734339261392,3723878398533872699523302990801,2466271563903735654562407261138,24340010744287881575528233358894036,232139436386788674066752469,28383162628575065184542479626804985078633587101989808814218656532208722903,20852803126980523401078909984089050,1350403942564537838235371818387785034736603,85080409535659166788871830281772639196,297423793991242609478181853,2525699947904433569438148830174,31731822944967077962723,1047163324440134315857146438546405416192586019798941644284966798291143680637014713373824558053,422945898120044559610815676075053884272883607099200256659342926822,1350402616338675437877422097699664854393834,308310325320554328553399276,19797969280834093634738913020617709,276871612317904150830621678,232516304045694842832146643653926053838228247171317489178360915423799954285555,85080409535653122159773757138315387892,4327387410702207780081047402046662675812707383793791345887115930182650,3179097727815043363390638793723,32026880723170248696828,31140950614475461436413,20690147664607154918396022307562495]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 22605559725804647544644407608510727037541293344570076559958991753625541099897866928781227937379750020880209676174428466111106871532441476433790481026265634579275931900984515860382851218631622104217455479254197372945093371682199509920103048273164292156326215624633692770498857087325912074713754912704486464307293332163316056378364059017631213517498914886491143634272642516481504744838748951718423713036676836264816147927384956821103950495714787068448566237270834651845610163724453562511230701678181818173770092831459488268377346513434882092767412247036184315604434908348893957594731063368698404497897260662721422607636067820835419588470146469222517722254908368316193307927927358318704459034571782551034723528355240789544585154189050989382584578147774434573479541984617793308778139827557702333948852372656120818285231659623373198619779884932483509929976248399627650696761843964195355680844129446814411473451446830702697307729542805836812126432775270901667934424521007284692087905367132094500170685815294852215625625468750975251800753389435300883505219741108247310512863920673332730487070395219826409529475007450577372437163307323859745254032561547295557322172854322061083485204033845150699333886215241346779722362324250108097764343812862178465689820193520123023660019705168218906875184686183925760718934539064963345428830061159408893941580234516904927388159880645566167168348775460420249198648027950901774339126325612135993102394030061891624342211112938275462748039587507348718066423471912962781722272114997275319979423476708853689635512562873180391194223530457566165917084525630679838581854449460161996774641103471442534884437620368253807052143313957229053099405447001097845940603210322804994163594846274828840380667684294734072565823654593421979564325453149962891179856301489523596381938018239952796717728970098662740972580461317177210135458173811049377295283537012477674183834677202309093997220611731340385903694835800790172530839109975477597296640373586577248680286844214009977493636965949655909274468045091954866346967796140136025030215733484924708788351018524207771424113511487782965262806633698616723568992800143433344229613995148000549523262933190495919561360531749353483792020537470316513648942610795932497019410943106081694575937489896244460721808706015247484232325160861846997373182711403365098288028619853150603577878159354665183586112688481819081271557286452109870014850135752693463476781851124766389523429518553119935592348639181958935816458064526347909431733207677763334098433615613790761776981724119412122422304155518452310513506518016815188823743850342847163183129662808754916483430177497130540158380946376551592261222001344378668289615805661715054655078608990200653572507410142785873729668341606176216771880407418989711913741896013163657061667210212507563066629044207473261005605619968875475531147923123517003778848164532203835765860082878806089563084346864275608314065996484066639921987409865666587316361301073711927478587266041706338690709611679912601751864527244407992630569461422428119477063253528874514234130002518673283476325228928454149082920091207219797037844743765235839112674441595004750478355713747704554870652965424267944336988289566687108588529419224463238969480703095209343642848568078558865295109436260631716213893699291680065413410257983405070902014100891932195214562774919348274347135708904718904798135618898156141560823129515935132919493925187928590748448976385429000614117109333426651697597841989116550211330734031125964614963569720049776866649635207278249654833214699554372514810356463513218294191386032800555134840162128316515738992987561334257602100083054696454430157661886883828054283638329514956235678552117000930025483094463168260009100214829963878235451923486892359127312336839126558938453615160485429978703088981546002931522347970686091376306834892639530147958)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10385435594884369820824174471324672,2476177509301538271429877998597,20284846164661863190820631143326726,169497016033159251158911066434086282248,388073010326521318596191244,1350368051461203561542822072848544297296927,28383391822678336274806757919936545307233830355947808061101252823097975841,279289906697023172663288867,1198462576239126330816802366501,2466271567593102496904482956326,305892915628477941418533929,38570632877207892107265842867123512666851854953784967175775275,81963158404844186508904588581439452513537202882880702516732973,295012731564574960190137391,33832327020622881016240913838122032,1388518230497209830032462206716756895015993,3464772798604608487698159310894285250118293097301608555324161534633026,232514647397403838100439179894120936972559339765312939145514070550380855862341,34156647478486546852604745595626568,37634745028553745441874,25962682755250377431154673724073043,308312390509119293929661533,212686865038518680231740483573186864222,93911471977831183060870817792338395926229288199379,459410260233473144847770836,85080409535713575534448354480558089474,304677644146900954252748035,217631442927400348351374597,34535439787401395217670,28383000808003960835694683561091328054302188662949813089912098286634935559,671417487764762657886364121438880461228750170103725845708797289736,82161009804941877920961803054374732871601819532538618459596041,79750602738553392507648859915862988967818515041864429206643978,1372184672503439754331684571270876461704459,45169180348123860828676714106869330890039495597723871475062685579122353420,28383000808003960835694683561091349832373996121569968875892215592519869709,2099763938070932333387689927950,3090491791108113791911428458759595344858287212825945275547487803570684144837076239,1361294976367178526699416910607175887791383,3464721778320796000451011176972706335443677268549597799221043364013336,673062992322083863928519090621437811684200792417573844846622975257,79750602738553392507648859915862988967818515041864432159991066,165507384894864844945265943636241458459,3464721778320796000451011176891033915490433854657653560446953845073180,10973240797101630572086985925539460442811180317,51628377710592687136694955481455146261825144471251193711994142,11463628503773587411408647723206762371770394004,340173277405335086275880247390921207473121912917734887876926175262515349202333,3464771155510458232880967944641932709910332328554696637951815353542108,6228819237005011528095846100632986716619031009654478382579,8578357881233840226411261038273352949680790887577290246864010501875370108476562620521006783964671]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 99708363758425274371025569740638007156191839159625857704154242473012390528948430407965338360225857356494243779217724408759487764572311396027828380199549862863858448788010906673525555559447029582799059188943959871117103299427793511819789997407971721765998724773683313988152397579490846695282571746194240147364768970025418786873650976324683763053758564612414474095810364085121758436855090077371089895513273796630691837431346008701757578381595220726388841537759440444256780626390609043226552704651689104019575455957002826128978298321298774657754063557251807318796461432440016462278335200054565080892487359680091099731176820099442901880174641185928887458487953338440254416785172998114874168206718552229860932023523239530056651301008602390510778986978186112712916632698323315030652811704544923059507833692593534421554189631101620373029159756059613366544366132807046951718094620295346898619830142503349891489456485451046957836077045942384544909071370192381326428910978827138569824773546018524554058332868649347809379392527079951397043962804258179254766017037295901862235575692736625146691308185411420137017209039743828793402426866875976412997084100414664032334334972387553966196490459782141287297315865959951531982009326057453325043798377642966523860574190686430341214051915255361792105318024730125626761082398597440967553028513333681445663966706828218090000221695886455951043508877336610257327758246070990220679997448936209379883622880088203375114343205109658131211093180923120615359914222715738648269353559966367239501880537401315469769280176231070570982832768817025265451505892375615203152857811612193882303042134065245071641198971377858918194233732113195661913470970895039330915489945300290863617380819347008692951583179952319799285747269996223135922478807827926788263312625244130641779231688690520031550451899720672535453159697615877935717601831381837927633604143216817365877312509188260035907885946778209238064976972858808420616556279651123684247376046355180850673722116401526173032423603256924260849901628828685486140346566272371688020920643513987030514551548967735377164182397831222846682171894966146553331421453681189227964441009192163563138510129672420446766703515559196333905480129291756763603615819946624796795179368375477954917673099470082617732457819444518940670700452676556422157649567688122772871756751268484379593509713751639744894094214133295854603815711955048055316586161494031420419835837892139843708109328106735502803379335743884113508890104126924290292295042220293066120585870816993132802296872960306913397570615436203082764629190719170142978828078932880871994915655087619931889388358889069186102828803667719011656588421492157659884386363836845726239459311089084304289471665695172724695873595603385308881618514866482622217751797279131113679661384895421068814227727126551817597264053524352328438930077075087969154539019287223142615305775481838115528101112171495586486285725484775385543258129657516950844866477412658637816276013911453118420220835467646376104213630319166783108924111787020460858498083925977398150351397307822935566)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3464721778320796000451011176891031256628685132263881888775799908214330,81960142549409504136519057792832087552337667248976772159940155,10004900201858728732527673728225709825912390724984956692028,9710661058012478071722871099012850462657592813525705074237,9637101272050915406521670441709635621843893335660892169790,3464721778320796000451011176891033915084716321012588107017233939703360,3464721778320796000451011176934594710754299223977446775479981172237890,81960142549409504136519057792832226222176167526416075258766916,28383000808003960835694683561448199872493061206751370044347243309889103434,422939670205175293023805075304081288512015851398639350633786156619,290413231791265025296509805525661904367145366192852892346436580852604289033805,5500454463458105634316614830647366894481468275340055638079120602474063,34535439787402737395280,28337333772007582901844,30830530399284500837718460707808853,75109576449606548619027552336482543197,25962603507745049944881226211927663,116928695490874949035997388824733851834142373717616,1257883702847407281449993217650,6302292208307815094885624996934650704305225176899460179583,3050356800613450082207563687558,6958660153736368091464483984750540645286422280,2786699488504505026772010986626426531619814710622084201487779227750525743003510560,37340443892466804991786,422945697718682639628744925602952859233968044705118009433605449614,422945697007493948399610446636936961943577290247513004542776485776,28337045515256036632467,203122856667808811686569876,24339961177118580614623372737947541,51628524925955447460551420912516856534212935037498981493417878,51628524925955447460551420912516856534210869002162726023636887,51628524925955447460551420912516856542676743940374692804077464,34683500108955326228378,34683752310534458976155,37634672962161467303840,276876482852898336198141857,301058836402119036642305954,422933242330386635690852257381280274074269768450031719076599343011,2337507670063300966395765467045,422945898267164122033466712755650054946078281911562626745985574822,34156647478486546852598143961933735,24421288964529243737228144368986024,164842852383184686497463024529152026537,1350403942564537838235371602210602991921066,85080734004695224972493117330371520427,10973240797101630611707111811769702385456687020,25560142364285884317203354672511553912625820488275871660292140642663715293833953322929,156867727846904408840717657774124083123,301058836456188620181383092,3050356800170584100454366062519,3464733303281209570662878361317156729935404451529152616793503318845369,3464721783544031229240379007211206058568694405645627236919500439201723,51628377710592687136694955482104341839974136288868242937522112,51628377710592687136694959472871681365097576772462572152989647,30505942512520507894598563736070096,1901679023789650071942741010386,3464739885298801331355736109604593687304883382104554042845890086348758,3464721782740317007824345327222891000430546251212783374503138569922520,3464721783744873964844098937432220910115682522311601344050978530699226,45059722964648801356321708692663229599592674919146127921067054322175354845,422945897874818325173575258534220813682877401579409168435231762401,3464772799809812020892036463648336261600297913246670605442036029368305,127827493537112601530358393165198593235420314039778992935334816811663498578389285299595257,388083932240323171526813691,5890380919047547609282983130993659880541946946885195508106389144226721440634616616707034246481557328792528895]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 302330693453814347117244678529174237555921853253191248354708763217756532503187252620794362824037486642365794560123684336540405658213266802996400899587661016402759674208956096356588271551446847674434542199211851495174863778604829174561688728142301229708870192894545021027780872214957239414706484388873858563872458988920298838463911029618338129717460267575433793053464064629654453990146253811978537169175385242005638345794955099204108426459500695182349879124871131727592352930448619328655563021931555063921450037363180147745752833375613218740000554632729744075578908937847003037073177356196935366292423371329708338418899712175002414692290376392254842635681163143574069005344578605435095157777313572596114451528811675608222681511766901283970827459578115977681381255588706901954893755489950834490423596304922416275930305488665552826402673553322803018950299917267346959330324300237397088085699548669622836735289733482951925096883775412014716712042848652055116355028133961802873184531620407758055060933105024675870382388869963207784635050730005835482284696527160531234931527314500307197495230958025232813925123304459726766612752732601752320770618514419923944806681930629395363242119923317254478000096568000461169667247036461571210726666955403535122942060103850558655686707253119745949671049582690734566029515712610900774309366635602006013581099360022940567890722705411550889335326816691050142300930646883189687934928794781546434866833362388070690474586874548474480085039800202443713066402192302376540641240145785335282241909059827283620717429275095213146947253192218063060228037671014757144148399117319765879347223244277692286389743387562892683785012096198867357545036174311011797180351379988019623260191908624884238460797357719214338244006874216789576549017682711383532938777390479263287788237159411418194477514489874628175230755896426335450511664373092651245534316382543449963823576499302729779814523795402914587253641229427106624312175884898873107157901887211277872767086181466980597979187313115956335435303983695215214780587674688250301074535681465084595960103381861927172299990541048630870407411929149705739268085086971652367615608691578614887187557529037386656337582920936676508017287521981133642565160487589446431841560736286656225005709811340234028033916876252735728527294068924817027874470592343404202515208954091670005977382727905563819699564013749725086196618382358179894690055875377959923265992903524538237865172326827264981290478975012759843572998318776159043624873319255803851458423967482163556831329167110085212443972928369887653609635744623031487949397901763220727170911676153290648793287134463862200251098097328387783559857555051527810822220551286906365865565007266932262772620070166792838105565514366189563100517552865462810331930531136853892741427144197691128164186946150704163583953148048842236552845730897940680201750969754499618258797086671695684926507245759639266156457796872501616530284968179586533817263462727637486556073863176018277470001899855580384230732995018690592814049871766788537485963242872367696400139855836540108673173931681124981869820529396465106131724445382584212677413642980804170982546836643445491413458203774153059360201281688)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51628377710592687136694959472628193397722848228933062851209411,159656362607251300110991656662532859917248644128446219355336392666229710897318337440622831,33832178438796863478068328027957493,35450833958894656408265357119831693759033532981031992064785796941908584707,10304583298566385860388154718005513,305895129976414305964140810,20284737160649179937807856760137996,212686865157380271538707378892490713357,51628524925955447460551420912516856534207917234794794436700432,232136781154625934971644177,6302361055265801680877818334616434099055420245544254482709,422945697718667662159742529269820134879156177688464673947661019414,23041778044314926414897535674624281,301056327482821820817910042,51628623005671524557481648337889782971114131298305162167626011,5621571819771113572481096450718905052677689250056376444552123815602461,212686865177129276496447943445840832800,422945496459108248794452601093527096771625075235510876866461739316,343798405870441479173834097166521139848074177549564025989330815962658066442581,51628377710592687136694957478786259118498972112983739312384348,305885979634683029872814429,5621571819771113572481096450718897076255029265349768551957086144997732,22828264234593452811222861366041016370947401202687227326754048212072563520121862236526,2971186667128732985179490134385,3464769506390290404891706793354102112383452903728406048127223713933683,422944692818431650387718136749398240328938356394372159023298816373,422939670205175293023805075330003019390805552034521080383513831815,23071475821357121313181246740796626010360001402928321828573915858470693282928049170826,297428516934256602317957516,422944692892006404683719537215958471467571740636233494758245706126,422944692818431650386781478225810927426924857762063932065112828303,304677643588342438729558417,32174923050122514114965,3464762924171316467168665920919341865723206273798999606337287862266263,6302292212327792053088401212404268833080597388289392421272,9168649468946111891971136759835033,1241477694046077295467733743464463631460763,1372170049047750791884204135826368354396574,26566338247969645963680,297423793991242603572079009,28383162633512583462580806353935300865181641562349502178416722330003089828,422939670720108761993680725212011723969116213850726262509005089190,1399409924938080167488070440100663796705711,3120134565952866737939862630921824930836599082576316685817820550947273923139119551,22828642209828905179316314002443686147029522109416113778835480277735527397330782923201,20690216989249354899680421005208002,696981371668339543485387276937086462896580,169497016033159251158911077429206133190,422945697007493948399610446636936961913871566926403720127689697736,51629113404235101122999322099235468973953722526906517701437899,28383081740502719616959800402557771601390918589642895321345020822015093196,307090181988676964978174413,232513542619168447166010847737941816482233143509746123276511426927734371035622,18743095767405553096919518754417127,28383000808003960835694683561626660284577655800889734813844388600608860648,33751197367694818747144025395964393,574754161189241068944309206533695145213000619245480432,686227028780653512265758844081897832945971323659194425897888033274,51628377710592687136694955484619469588897936105308415467465211,51628377710592687136694955484619360630825910403769571409144316,10304702155311216668300309454006783]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 313255992402656386003941668183832808195747602928897034246271663910239530215177524993898301695023415786395696038157703589295370463323491290549745468737272912770618398863214912182027118495290586386673820476755215415295842135890064647974092185247842755239547549557087805016788599622377835283472305514223593725985678163830493419950542570224294043154620950002927705699228303344758445588851928191902802557924086549393462037706089255775891395434961405366916228528709632142754060538357460504156244008933551985333216078714609959795838849775008840789907333384945409818348359812001489547657789576520401193845373284405446830510216492663257944159109723233152156863357529580316431452902967193088387001609447685573517610144066438878597760642380647687041590483815289350625574972469783263376882774334017226397354499529039502172371903499339250870482314792668393881552772949409265190160283096056730339228218781813965255780818493160303296779845539332487440909118385413482571207312245442211479478325731086509725250370717070318951349479039746251592573682988010751084441041301458004421426273482687326830124221130801673788578011635185645397570421708729121197655282245165840459881064241432199351316479391453217713371604279330381981638919105041926053978421128561639940696458189790958064672391664425119925996808650723253387813809795685837598231804485723440186492413577196910169131376254268478335823351476757280578932342443227838788730531330365752079349485890395815812311709270704239563688362351603812614799922692512374509437199750237629922645050807152968700521995515327013845485934863389490248888392635088754636522407980460082637308295783851609751148682765110398505333359132568938282042607281759356626345372289581092774809120852555992051487596091892061317621281826901915149113892702292297861436514492733897411062846338937746084448569392257901113260518295782280874896994261603151157895903047313001150616506708779902597084048344976362847216597684613181233084697684900809524884050993093361958964010472438286487295111302886005413632844043796754961937405327959472031214969844512960561541438190415422530282822258846577846435969366650425468905645899385577694774101308545068469336352206665985752267718300753879787059376767357333352041242851058309031093615768966376547293053671846267939491670231129299268704024504924392816535873419910183127512822038323481116825910956669694452378747247014860433390786778030748310309407640337756875984160878110892171641834024078320016684239447039099009697469233692284039468282585429196748740910148045716917277903580708238536916596343345713289599701604801275363739220682186484884975621168040902376965789270002647367057505785594469363314230364429904964792199680758709607857163784478275397841165354747112967629011013124284738416419642887981394665986880017276998152298799862375528070455668070909683182936278204633302268913582664335000088099546710614533706143852170574023542735353960856999429986878551047884288788238606592963948037146804210614061149029355111457345588231562948015641725724797303509436891565347552128437494866230610697247451639749541152459264)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [264782796915679820830583320,232516303830015269494941525296589977770786182039135371317252863856304698337943,28383337868228401884443360936564913532672505775677791627528391994138602140,46493628113759558468160966499475016159364567437415069911202022278371912357,20284826335856732030056890752543398,51628377710592687136694956814171993830992550018940830961576615,310731423892980938812467880,310731423965038532850395817,36602538098514862844586,51628745635250732758069009420443016521440518296888102771665579,281713662087026933195385516,310731128745075759459642030,6302337110022618812215981212251575724416091309246361545391,310731128745075759459642032,51629137969072777512159727907948791810506998195555459308890801,310731128745075759459642034,51629137924163755021844334937346972239999062978436887666404019,1399409924938080157815483147394946203953844,51628745635251828884297007597631669285065055509152844721072821,28383391822678336274800762109290983869246354441818006925197542294872828715,1045451121350586343503606237790802301070126,6302385000508270871242804667118113940399502889269111204672,305894244352561382026783553,51628745623277015218826254537329777608204190587601961430199108,35450833958894656408265357119831775435442549534556375464586906204881693510,36750094003724708784967,28383000821169001802238374529578646950876150519772807707461686229055482699,15603912439394650817533276602296887490482895818955569918477999949125158974062270524236,232516303816527062210778373495214654152267056591265252088270680300708550847309,28383418782628418512081574159031423585242022215301182577576987659376962382,30992789678531565876379088396987215,232516193402065488502320187533314535248755928372026804857372594820653436545892,290413231791265025296509805525661904367147360927272592280919435216873766300519,10385831793727151515569405547260778,6302382007352917617553628185941829708734441068446443023245,141255402860089194351242513481100120965753538801287558620954853668734165889689998382934928,232516966667292003848370488913664068682066861603299264600845043264177376242578,28383337869874910827019229162181388323006170472491414391328629279117716372,28383418785920030228490576422338867292765503279034011173284533013400955837,28383418785920030253010505076193089021845783855618127218783334415119854542,169497016033159251158820963654676687823,1904750941136227919183960864669219360622524711632213417446389805517991118977805276,232516966653775820776334793416575560110805715642427564066505579680990109707263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2993684542253141667452921221390109323349418450625181036842935315439022871717559584882820955396746452821422222923883057575190201959580734566076696149746785283306410462558995938611939344246731465077271789531978222058880468307622566531777031444082845890096075146181018993185051070736687875689610503921024871375618984049003296195700068398871278592473610946048437641748227318413108270761933439251773546409416258911086694503188571467545707337473077576406520623746376582869806150113475621944361791835827339811505453935241190378447962658272968167764294776595151713129829776658010608067654964844410524222784718576454347702668392794313250025207585851770535524499571111360256137154246150194609410519767851912492796782599699514011301273361874688632304573879502055639415226711276033558724773080545103601697239068399716376600641267855915373798153571523592228623451514991199192522026727325341530900312305219825278382255256827878347252524038107927612112034974374283912076660430182694691098025994853633803385312947458241958671700514881155283456552992635630396335844676769372623093375146088284849955993084381546020828554868587706925759240887031646408666794903832078499986720686216199780646935212575761042654557872066538376659437988047340931357015682887940330615016148325725819434198610840931716269654360130134799648680919635723133730183661033317121221605712381311540361850415970951984328157923543607740568743333489810302703508707251760082195784253686427813316257914589769581481791906129962128300948467360269147914427697367989792339187218196789102552687694166571551300216719766379417410465647854794065123027304394540437660590725966225120577099284970498870749217516011149393950417477160439661341234089638647749168171489687334528131251300428877254994876982663057532223044366311485118707294223403031591201494008945461443335146841807405778999743404647182077341098803574244419600164657875479844723444942680886580711936700454790526512718560249843568256424479858903072538776128753655610118996585903280781299986263523090754883118875909740625148309370613944952226807700570522205997299855214529054129030652932112335463782102618509442367316683896580575360984897826999550600269017067262057450373225213965264748453327036342755498397930068139478995308271336131471508979363341794234978435435703966574527694241097018329123991665592105687019836612071123114606485336698260009559932955748316375307440235430267622556119321832278411765986264893744752365507079955275544299100798264730688136322437618502628050914710361525489606844756943113191822842845494589178900129079658017848140789053779989530997272583371201196201514509695911486141151056977426119195647222474246986069333635039252297544972867067845059187814218131608364729309351070024948768217190600666049298835203868824703345388979348395247704874029806950216566266885308092371084005074131436708056497639180450824252980307348233124108761267099539189264399579341733448481118494586162351506354119243772913201032220376168587535537816100063819399626917075179385232200773767043737426371342)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302385009644083379478902892472557241590270282544904056053,1350368050487370535503689223354238159727884,6302385000509118326785597857497847108438412552296170171847,15603756792205109558118913360835919865216360719063330359032972263232926426757966474700,8578361953813580211739366024564238849138701905239679535249292364056602772990006973255331956043263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 217599208854031187916179263771756950317800507540547397785214466679679208115177978297499844372752847502467457106516186248677850471651548154760327068518994431817551142110713932576199368689105625756830810391301160986592286708329742761875299074271259960027101903259760338969913112992495730639650795457716810003540580710905517592106332497669567631249717603931028185845337311260347915131471596675199335169959501562124401958960096697388007122765609586692939752138232495366793453661819333141280745206300532760641444482296123349291956653321578418018992643580885161103649174874676180132871853280498454097176041451452265016443511073984263076410678770354231081008819699331004727832916017623760217298613815442460248478660856353508303074084648028498788246115448328954282800472185987862119365735086779548679276420726092561271464835600840865715687445467021255672682734496715797328344742752275032087760112443041200194142358281751147103589966206111607614340299290814504362697809523280533603302864148349850737478089823953995950211280341456711278980049870619904547685974792677179505831092983967510864767750437894723769893166562728697159915609318747672661730433098886085654580889006565178387863135393738573219227887839099579058263971055653566987790312506606285538968828976169029403345851964211683254572737996331280124574858337368243061672219177807335608625289281429911249265372551080155711830298930179625900997201343688499210155301175204456094690159154663261275830931672344524725062746422971708155517739803019258479102425229852442979511818396220124592229310252698037959349438275903910596957620465968564105960361171232068582641882279101937013166550212795094779500660589023837768496928561434070903678426684305208093465881236125427568255009589964948860237426963192667522257537829974447824125119377947287907693011990763816303214934574837420933240436456002464106483067188747825411652342292762576669737533650773857557342205947467406816281247969370018406559976155260522656872327745021971592875767417173807358263166577999631473311768519449904840633123935148007430773896220860155837995783910533735864791412255183106252216901828894330292030270294910614192893308969509489882322316045941550491413650727733116031379261911776294566750265796357916982390753448864605411791785199027883353757257116043498764862179056810024744927689225367188484459921946894683352630124583431847207032162294830127817118181652273741219601511159485801185368537982633968435740169596685500464158473636456126492273413230224245518406158737093301237305533677968252690170571248612678087003032845983587381922189468660234025243968106962043705855675361145635244028401837409329242997730400710334745657510219522083078641320357217694928296381457554954098573112355908278663555166331852769319126979191380424607275963183851729255413366443271224973885672648698447610582797582331713031696)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11062411096161989970016210907707303511939526526,769334106507357284087256429087933519688052309526753154,769322778442393051634653739370554537058564077014921091,51628377710592687136694955481455146237646333021143016672309124,769331548879491955007149572639476266192767911644802949,3464762923367724839409589958076771005637750425641554144171904898346886,51629088884306447268777592354340874690337930842035717741653949,28383337868228401148776656920757941371965837240198633078063237146672017342,28383000808003960835694683561760410301949419931381568394174881770362417092,2282765079138518616826759060852726111082077409423421344440862667610075654351794131,470400082440459517427749199533313712348374667071016688244575099774719353017749926219899982506650626440177853724766172,21238975293155349385127177627909038338769653300664205510784306021409399416597469444100725888428074720495396679141868129890303]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 27970406659205004904090871699260130339761502187904919550515400998482014152775504295294709358122475911194058927633910534083862488923368610810800718959904042556518747656057150098180640440277977965219410618125101397552357213223894373764496036890316650149025075773872583350744251426871610645047670813185224472854724407072009966757646163139883017913751555554862366994234803306200383749200875882136873044091705927127794052319635931638167088560589465592257783530842464058566034423079406145446087774887381133007043223878864005942146243434959109610912500899581821383277020702847452939723932227593574616998545362859558077783111831734370010045217509153360036991112083503212117215724817064644049932109289376502000081698397474647902338057073340508932990947196324234604695452506546275906659788549196402177676612122480614453398701443994655736719601133259708175960202159775215133155295238556161484158932203116753380888554773768664522581757354349311520427663074010637430454394773403419610852436583629809275054101017184890709295595811577650826084686859582653472623340358465221816715140790486066600040549520541651474272005022285775489080765092764043323487752924134301576843270540748974450052105579551141012895752532255962309924664222261216630122527113081032747475984100075429540246500034094474928693337091395144677207361200969683961640976190342804526734722201060470979724802886741714488513223397208005789271122241907611930606700833254159084731647222978214837441270851743663324174610942230087832279517727704120445289279783179029404605867927795576860419222935001503102040447434435903279141088546779502190195714828400477834774582473236008883335361225350503424657361041191786048094615185723935420707248176719478304136057402919018071819198927234451660051184008468338146215507682188099750324331308985307326806111753166766431689276353643018344212332127944839593748559917822035183832590820547659646673762326388887970873870355234712636465736687105433215827829515792705363195509780425583964601576926301995081783441459012401094188856308110119895942212290399554106618133829812849940665081339661966633675580384959805747059930368902155946198737522858610080183072704256921332093800024900443796663136693674181071379873653352444359416088630025367449168523996585079023865734867628711056727272735712314641358852840982502649068675559722127831867690438640707306908577479671621017984758572928048007263825243769795294340001002136517852856572501874092531638525265855181868180376132909369202555698870432058465857778872929310520200127959080837898082992418487062305704416195381111697272141144579055923481274887705269383093795230543099894005297116127220401680327049859843556946443563413681431591338372279162830391925188956539324425427428265876239562844874263636970011848359619320083548340001961299474782570783561203320189527908141385671312036440134621298849234695616710021380527003599000769710493052160)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [769322778442393051634653739354836139643871710617710733,302259202175839142352334990,51628377788416553376825175033775844849157375731796173131264227,6302292207942439685552899267383766972826562418315288293606,6302292208307815094885624996934637403759323544829976817895,37340155633507913838824,2971192717808579287289848705258,3464769509403299145077804436344505726975937187861154701680673517875435,310730538016849450333941998,6302292201000083878991083432933486287898706504847443013873,5149772753095977376074423686696063510867006332856481982215761855688946,422939670205175293023805075313386452380075639718493795590195163381,769333010381129285910067776324308982475787567577346302,301058541308290037895180543,51628500406018754767455978760424826727726007963992769961046441,3464762923367724749605429198306567483020155034914354756315658828296703]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1664772176263373069174541682864896211229008772379748838615339742179604996923710447308240174526379560337709050594603758336870198980020820120450983174804544340421561927972806959196342138932916385136102718806979718311158885172659137909340803672243798178917015985983035538249718230413569844630252073540365783544353404996022316292509813526476268743898475428400747694179376948750627645942599204570879100876517353083881013188683381094243229192330604115496139967711381250603490452582626298357611512685633950697534426522961573132521691705940717563611292847868696398602041558773245994492661142500641589691664229622799103456302477488235884379023938765645275240916366104273798901266518237977006094965827571019162287360404908410695931783313623951832260938658595678629216869714549865462586168266021451525679405678833345689405790665673766527064970885739411632638303264887285611032632358714413045854009578998622925155896069642062394596252465622676363791237575402873068908186462411165750277556048550138151672543028695354664184397471053379833603536667216282881361877295567562272087003876735690950431548538467451145726225297447869741396541926118717337865480989165573127277201233619204507657862148331936440217397237600365337502860110061008199045085138269967955677986080931670829665422480461425832439190233524761623071926172785242339256369746642548610074561554350647175814804617762733097147727087497469091060845355964791009177142361497644055383134107720870911325449417661995675003854652370622488155522411544546341750369781362752132291913542301446126849648991962180587006841071638756810064478500347090762375407099158776436516113364977771728697701188035939348298770804180876800693895829068101042296513657538713600121610102555980863538911448293898700471260549143011655882547003242516872977675913913368457967946645589543524631905110714664107421638804147177324964122557944840601048848533120557879615514660208910640861015606052790359117402753272270440928986429602215233996690098182346460005607247851275751113115367958454461104776257912084356924837077841336103090367888260278028476390701467787467023871693065201840035838939145959986458646364285344268716174339905836976066871349005864509256877112170429989362296747877134304826284558139508560305823508497335753785789196557996734044076743400459738768303035476487452765607010901075649853939431156237523397913710267890486154767453013137982943733101556930370897086416801407427750119280025028668484865877569088698329848766342567894394537284854757881562926440274371302856729082775977212271019393353256567129387042199937892547917874071903400783243170237291345144957450080143715862796405311951648619499364943304742847231499047351517598476852253985357323430697075951013986972850429228933440715072363241683139042589186354846526339533796244120893862016050049376457691033497741485490634835743288091892082050763782740104845870781932516567605174446099152670151088509901771516085367880307782804094736)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93911471977831183060870817792338395937226553209439]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 96 s17 12800 (Replay.Compact.unpack 96 12800 99875656068417070661906375704863358995135589515750800006676037651776096551631801603689800373498631653722844055177404475932214851620164436807655395014490801116334901703080390768171990852592404899966071911730690083507669641562920596863154469677521741536500436408056147419452627681693232301581258870843899549847497321525289283582761931257624751066031862488134434798366315349183737488938838414708138365797465128657992917208040382471279743930993133097850738438037796573512061381155831038004027527941219185685832568718285401457608357)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520778131315223035451176463501101601838627548191597625606144 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12895
  rw [show get s18 12895 = 231584178501592337520778131315223035451176463501101601838627548191597625606144 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 48 = true := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520778131315223035451176463501101601838627548191597625606144 : Nat).testBit i → i=45 ∨ i=53 ∨ i=58 ∨ i=97 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520778131315223035451176463501101601838627548191597625606144 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520778131315223035451176463501101601838627548191597625606144 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520778131315223035451176463501101601838627548191597625606144 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=58 ∨ i.val=97 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
