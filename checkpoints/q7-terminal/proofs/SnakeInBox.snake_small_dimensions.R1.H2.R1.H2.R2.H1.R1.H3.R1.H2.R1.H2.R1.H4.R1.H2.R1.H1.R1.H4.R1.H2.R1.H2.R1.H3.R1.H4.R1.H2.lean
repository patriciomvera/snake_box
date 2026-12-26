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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545476112387))) (.fork (.fork (leaf 11545744547843) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 95117487743109) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46732801155093))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892))) (.fork (.fork (leaf 1237015) (leaf 47830836387863)) (.fork (leaf 30238650327059) (leaf 47832447049751))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 88520954929301) (leaf 101715094462613)) (.fork (leaf 119307280507017) (leaf 119309428007063))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 50029859676187) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (.fork (leaf 18143888187405) (leaf 51129237020685)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528793629) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 106113677861009))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 29140078338053))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 125906229436579))) (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)))) (.fork (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 30239321546787))) (.fork (.fork (leaf 56628540153895) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (leaf 127005875298467))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 31339370061861))) (.fork (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 58827026571307) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 26941055131661))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 1433647)) (.fork (leaf 61026049810471) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 97318524510375)) (.fork (leaf 97318524510351) (leaf 97318524477583))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (leaf 106114751783057))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (.fork (leaf 63225610002451) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))))) (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 31339638579221))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855638)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339772813353) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593))) (.fork (.fork (leaf 94300641436780481776779288) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184537) (leaf 103916399583387)) (.fork (leaf 105015911211163) (leaf 102816351084699)))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33538661785629))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 139101174472891) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 1564735) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 140200551866527)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 1581121))) (.fork (.fork (leaf 141300197744829) (leaf 106115691389105)) (.fork (leaf 106115691389089) (leaf 141300197744801))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197728441) (.fork (leaf 141300197728433) (leaf 141300197728417))) (.fork (.fork (leaf 141300197695665) (leaf 141300197695649)) (.fork (leaf 141300197630113) (leaf 7121298999747529801888)))) (.fork (.fork (.fork (leaf 1613893) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5839069255))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921925) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 51132458688525)))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 1695823))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 8855446076609906966728) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 48934106587207))) (.fork (.fork (leaf 52232775721031) (leaf 103367511432038939215151126)) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103972048106303450790821912) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))) (.fork (.fork (.fork (leaf 1794139) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 139103053766869))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662))) (.fork (.fork (leaf 53332689952801) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132901) (leaf 134706081079461))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 135805324288199))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 1908841)))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 136904835916005)) (.fork (leaf 136904835899593) (leaf 8855486620552901755048)))) (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478765) (leaf 68727060930661)))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 132507057873125))))) (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 132507057823949)) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (.fork (leaf 62129856716849) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419347153) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9187586568371679461560) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768221) (leaf 141304224768189)))) (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345))) (.fork (.fork (leaf 70926621089889) (leaf 141304359002305)) (.fork (leaf 141304358969537) (leaf 141304358904001))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (.fork (leaf 9482770506747171700960) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3326217) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3244301) (leaf 3408145)) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3211543) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3375389))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (leaf 3490077)))) (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3211559)) (.fork (leaf 3309863) (leaf 3408169))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3457327)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3522871))) (.fork (.fork (leaf 3178809) (leaf 3309881)) (.fork (leaf 3350935) (leaf 3547567))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178821) (.fork (leaf 3227973) (leaf 3293509))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3457357))))) (.fork (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3424599) (leaf 3277145)))) (.fork (.fork (.fork (leaf 3359067) (leaf 3391835)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (leaf 3490145))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3408231)) (.fork (leaf 3457387) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (leaf 10604306462))))) (.fork (.fork (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 647175)) (.fork (leaf 1695751) (leaf 1695879)))) (.fork (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500)))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11678081070))) (.fork (.fork (leaf 1695755) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016)))) (.fork (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 125353990062096) (leaf 136349106503696))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 85772107743256))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 92369446043676))))) (.fork (.fork (.fork (.fork (leaf 95667980976156) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 125354795368476) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 139648446742556)))) (.fork (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (.fork (leaf 116559507521576) (leaf 125355600674856)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 13892960302)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 14227767375) (leaf 14228774996))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 136353669906516)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)),(m.upC 31 1 [27, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 45] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)),⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 27 0 (by decide)),(m.bitC 27 4 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 4 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),(m.bitC 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 1 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 50 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,46182978195470,81369497767951,151738241945616,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,59379265671196,332092513292317,340888606314526,340889143185439,464034445496352,393666775060513,464035519238178,94567933251619,94568470122532,367281180872741,376077273894950,393669459939367,376077810765864,499223113076777,499224186818602,23356280875,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,62015639604,57718050869,62013018166,178140481753144,195732667797561,230917039886394,230919187501115,178140479787068,230921334984765,230917037920318,459649822396479,477242008440896,512426380529729,477244156055618,512428528144451,459649820430404,512430675628101,477242006474822,512426378563655,24430153800,398961164933269543421546570,58794086476,63089053773,55033827406,58794152015,63089512528,63086891089,34536232497912903700563,178141555494996,239715280654421,178141553659990,204529834561623,169343313154136,204529832726617,521224621297754,486039175204955,521223547293788,521227842523229,521223545458782,21745864800,25503961186,29798928484,21206896742,56109797480,59867893866,64162861164,55570829422,32174977212080062009455,195736426352752,208931102888049,490440443531378,477245765030003,490439906529396,472846644777077,490439904563318,543216462696567,490441517404280,486042931925113,490440980271226,490440978436219,481642737930364,34536448719079703908477,244119770468478,230925091967103,244119231500416,543221297156225,512434432610434,525628574109827,508035312357508,543222907768965,525628572143750,543220758188167,525630184984712,552018464051337,521231599505546,525629647851659,525629646016652,516831405510797,552017925083278,31947657359,33021399184,31410196625,31409672338,31408623763,33021464724,31947067541,31946543254,31945494679,33020809368,33020285081,33019236506,26577834139,26576785564,22281818269,66311590046,67385331871,65774129312,65773605025,67385397410,66311000227,66310475940,66309427365,67384742054,67384217767,67383169192,60941766825,56645750954,302267762492004626020765867,274910391472300,266113224183981,266113223659694,266113222611119,274909317206192,274909316681905,274909315633330,257312834621619,257308539654324,547622564827317,547622564303030,547622563254455,556418657849528,556418657325241,556418656276666,538822176313531,538822175264956,538817880297661,279308438048958,266113761120447,266113760596160,266113759547585,279307900653762,547623101239491,547623100190916,560817239724229,543220758712518,543216463745223,279309511921864,274910928015561,274910927491274,279308974526667,279308974002380,556420268658893,556420268134606,556420267086031,560818313597136,552017925607633,552013630640338,3723878398533908715133967536340,33649887875507965694166,275657520292919820109484247,295012731564574974149791961,295005647204103767823323356,3367337155829698736959615799517,1851340786573205404646491160354512563736798,251482546378130106297258208,311907879299243541086212322,23909610725211147210979,2416152805,4026765543,6174249192,10469216489,36780085483,38390698221,40538181871,44833149169,3490025715,7248122101,11543089399,37853958393,38390829307,41612054781,45907022079,120960507810048,116561923903745,116561923379458,120959969890563,402469848453380,411265941475589,398071264022790,411266478346503,402469311058184,402469310533897,411265404080394,411265403556107,391704363136410020340699404,391706724319651455163306253,31289353326164871090446,33650536567599693697295,394124871286943072905269520,33945864629959086248209,191337842970898,200133935993107,186939257491732,472847183614229,481643276636438,226526510551319,235322603573528,222127925072153,508035851194650,516831944216859,503637265715484,508035312226589,516831405248798,2525699939344351588937154498847,101210296609,696978714916347683765328088780951430402342,19797899952565706490440786109403433,111947714858,110876397867,80427868161524523740622294796955423025,295012141304800008190693682,114094936371,461828554846805744978694453,473913975381508598435877174,494455678061052546466844984,24339961177119318538449310005236026,3644784427818549221701916823867,3723878398829110705291095970108,2060145022143449308805405741373,113021456702,116241895743,301056917940763964056211777,24989077512599129068293972283920706,85080409585215455019622469322819801417,85080409585223917500413821525277937994,278084965896596592349352268,3268312835528038054057002471758,102823137616,116242747729,102286266706,113023684947,297423793991242605182685525,28042366043830084112727,229723062631056051436032344,30550979072081988686171,30551231273664879989086,478750269027835068952154463,102285480289,3070237586602510439716137668962,101211738468,3773396000105323967912179667301,308304126367774272855937383,113022505320,3783299521305122794240196153705,470287788290532664729211246,105505984879,8600633083084023788327799076557169,470277161668759962972721522,67797605706495997883648211980384342390,301058836672367999631790455,102283776376,3773371812585659403319760785785,680645826161727554313344698854611398824314,24015571433298488652639064568369532,233350725533615475407917437,233350725533615477018628478,3723877189608053071708579172736,3763492480381354750471275680129,4169522301286625155102571368837,111948763526,301056475002715806500065673,102286004619,3773395998924588214412358717836,37192671763905632932238,111950074255,4129922732009881355041239863696,102284038545,3525797111177821447951515521426,37634727005355653271955,114095002006,37339687195366940021144,203122561411852428332896665,295012731672674566863458714,3723878399419406515654096589211,101211345308,308304126367774272855413149,302259054529800367040696736,34536232493505190302114,3050428136091370625695795515811,24339961177118580650671964993720740,2436495720376259463441191571877,36749283289814641971625,302259202175839138057359787,308303240906033336071000492,114094805421,101209903534,3763492480381408740881655828911,3733781915305984538622387294640,555392668548685884668290331002590109766066,33650104160455031427508,3525793483219698919142050632117,101212262838,5397422868257550026249611619783533401472405947,29856974740725743986936139547644348,3723878398533908730519077163454,5397395638355251557166957296275062692178432447,99062550977,356638134624984820550341059,301058836456195225305223620,301058836456188620449812933,4594126867935236553,70456386216624323759461067773664432589,250276129730064859008012751,30551177281039104840145,23041728506159402222755218484400596,111946928597,372358007887384040822149591,2198811232685478125122112393688,115170382297,310726996187977104564818394,461828554846790351815905756,3367340786149004507199608328669,3050356800613450062417428124126,3050356800613450082208637424095,30830520495764186554687255288386017,250273620774712451441103337,25196810869396901169081298003134810738458047954343056286340007351474652364831483400703]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1781450332191567379452356670841232124801061613979512663026469059895943451201626789617605408148049095861132550941705369237914269197734108986977807742947589493831051110028184424998544476498099163681106959471467855061551400786230529590602786846216045234537294569694721551496775842677946172439211548251728623875715528747305906317917473050243806288172739306455095286479159676880727760441494243734088632586563833820641977150077732074376142046412220920853134607665114555629628798103279341554591229720783226727309826641950055659019555384658047619169598886001584905467836467569609838830488822434061226796088027492877224144361035492572628168643397785338499366417980046876661370641809176465427813369264428966682943360357955212685695429023566543269192212257242469379384829205348008467444055736881371940147510179022047074336812022486819405767296715805860727777421300390660964087517615222688107435544467519857860405768925484818392034403659532384234927379874320511837016144537969645094443201305140163203949505009373766656540397444608838561910934825158628327649404976697027460161442625183964372280641803470253427310666851138067316136726069946046780092465846305709951917694418621787788158835483865665305385513477460808513226938143391767236557647083260190105872483252390117418267680498296861678334860317089881373820865052088457214245361785828573526589392534192307573581610828514053222194278550253081353587839310497024814896269248118549150652380278712687153871361861423127935259539098421047096849715880422613507645184162487006955000283131538241009713409297731586131465742232284594855162932526520357391144898443521242007546711528276475532687010258337216351930587951204513187882417854345200485314025686028805861946218708019475203727046073830062125032308034036285530021307113791037300506807824868600034704761499210225382148803119771118145809868865062593866614578159627409107677712081140288224144471013437746021108678389778268956146119842008287512591011881416769533113453804630029910162483442121177513944516834625600983109255787577066376857670707411723691740509727376065995250648743951286990638121220396149644747246516137555462740498571736828111918109792176005202348878978883046531217114294118109576294366919943927610577941374627604844356635716364602906498880529434388485222461401548993609674504519832608549023549746616703894954739623571932718738147127969137813430490867306485129453550710767436930570077554935024927055878452236358318520032985485393213578238906609157146031072076124219115699355937586462407583067605159819085631372657122694288069757429206056076490355725019009398659372178604885313003282865307073431305310519074465450311430756433999982844552763829174604903245472065784453698709491857036685785728336466011675390088038878401756250421823881070500910348933992179229877731907940733301934222851588903421700050851275938394358393535673033266037898391990719048208593090620691609938644121472425808436007927964210253234301974564720468897566408061401353579559216469507026921781746264814287742274501490650975889950012192162332465025603123648513668135962270941257667432028740566128317166312185470297125503818004429427568818919116633771948024040419744536769725775568781332814884729845081413576865812514106987415341416686911345108640377444311193913946411695579447494106780198353592057138430886400518642353527591321345908265228783485595466129307447067265111735256070586167895792893481925817114800562326267925314232580934412574699643317122230934706922765258244156631205404334879629619999817990303093493416197795828307501135074331547131614315670102309617588988669417912222211682697100489117852311282425375109446181243930126792764149617175004235046545767091234771257147677760000838898325177369392021380902564545350130482037915128439618936930513529546174626310898949362550035574774005340577091040084780000395828762302764875743081885509821326725165406344453294941076552680928216115315143319460229259748445123192998231243139279576105942032032085837118430257582487679099672626398706018566015603702564207613127977612141807595210004513797418747697565118685299508654493204651065879911548867887211115018036524034049411533335756007675219337097710200614103629720414869450835090660854321067933522544369862926428582310008846910922496209111175911663775046613368429807500806476820698715472287820731875113248022971472348465594370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1938453072505124126963317885601132298506762,30506011840789780536677421177147926,479948568225676996370371122,24989077512599129068293976579412531,479958604479581744309408309,400169500385016218778800694,70457359891139638563532955323616924217,115168023098,3050424501049680358194627777085,116242682430,3773381483992360453135567295040,1938453072505124126963317885607733932200516,30830530399284500837764636974944840,10304662541229516724192954207572560,302259497341767518455140948,301058836672297609680687701,30506011848043778176258149627236950,3783299521304960605267365433974,114097164971,4209150892753042071183292895916,29856974740725743986936139279012526,115168154287,253228318989209752806616308309103350454,2416716485631858346873209000631,195868859424670205243167432,3723877189608053071699988222665,27585315141253940271372237661835979,3723878398533908723922275439413,3723878398533908688737902826296,28558900489821458297999871284515645,459410555597551108461859646,2416692306967892101700038824775,3763492480676610742045980365640,82955506506,28558900509164714133691705498047315,102283252564,3773352469772257303686535320405,2436495720376259463445486867312,115169989523,85080409535686973115830726668577969045,93911472059502939130550524747763789211219921376151,3367345621852282965716307153816,28883270503974387380156560709915546,2416739461273719756106645017499,3763492480381408725488492254108,111947453341,113021064094,3763492480381408776077034001311,301050571450086497807176608,4209121870120538982411681272737,2476177510334501825987165655970,305885979562621034839184292,114094019493,113020539814,110873252775,295005647186089369313842088,302259497341767517918794665,305885979634683029876970412,28558900526089675536221329599468461,30506011840789780320504639868670894,249922448552422044946299815446302036914,37339633152170875229108,24015571418791378817272311907095478,24015403004543193405155310282773431,372366714822651027402134456,2466199027616526871086307972026,116241765307,29856974740725743914863152077509564,5397335743342004957008384139956039195459457981,23041728506159402222755220095013822,34831632655246777521088,3050424501049698372594478257090,111949288387,2466271563903663596975080739780,2416744296976998214634350711749,3733767407458171298338078069702,287123632921345234632269049637967238089,189424401348636873194902144500269454287,680645824944624516937202231289189549872088,3733733552221550857218802979801,30830530401702795198825277953577946,489630011036498777707058140,3723878399124258614864468775903,32470161148251430589409,454574999821002989960434659,29856974723800339718409370964759524,37192743583977506771942,275656339557155325174387687,3783299521304906568672933286888,3793203040733890052314860622825,696981374102783361978372380764608531010539,116241961964,29938104371886057809117016161915891,696978714916565614411619260658350283690997,696978714916565614411619260651752140182518,3763492480381354750475570648055,114096772088,2436495720376259463439580763129,23909826915584906826747,302267467254038449236808701,29856974733472189105270564448539646,275658996482860662442300415]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1299145348991268939030272299899506771235181709210273935124019276913312798672108205249136475648987607666294973870343660790657142962783874268156074226069375271753513556525082563181874483539278108250603143141381893714378255160928433510155523427130027509345633082982954916927512494156279306931557238439328266969339713875693033273855179457227293500055021607372629500172942031400774106418490477543906147672042402387400323829001634045654922235709234775516628904371226828624691529865945263476947581907405990828294609540719138512496539684736875665938469970325193972904391538679926984806272535838868529086507771399637403948129247835571846524127668055210659612304377084793909376123494806539792511458291320079493014500121738198891989099763458141088550348296319320794452293146572461943137401670713413912146888276829431368774314366556625527255123951402121289451109834316831642773312086840961928721485242152398792987138814437506029343963313564768371814442066803567277031442420404578183008041019520445504873450148228291252621199658215576274990106695541125163030219287180926173673859924560321771347137498411503599267499466327226498261014857319750527998063368947608031466998490553879931051561814409053090707028652970531985536209832356575764368043296418279931722289707557431842996920540573153222912368484275437204733921961241607299660945573848763710432065653546752222744950843864029952325670516137097538248050307815388776400095612432771897935461817905301509091853530260193437520590509244387426262992599248651408465088315514849855902118887054479094624441006523099708898166628459953150384118292386890930699024537904275980695277779328456752610089453843790357965744473445350747883305562588154795929397362685008374372088360317352693140783689832531308481080130799624472226661297356887741266952038814255102065326127669624124909870253969877821891537748686656527384396157610396197172707681361317575426909654055809259336666372918657699636682511764322385402073340999902935678285342853207978859568427504272217353708883051180110789986298569792082218848417296659178887170019747585638089301838606926970831455615365329118888568091898657277908619189450982951609819955868802162005870415487836866674329708560363958349254042148015707705038994531426336886708748161761177859371947781180227812321314471416565943110686866011261162873971048512536069644711163224254305742551054595302754259478420782920914822120630343674526299653832470905856312415533999224337234299017456414023220954290992482337909928679372441675130391393886814653745150812455077829921306837650669925193555114348150062409947876941965309879058281222159189073694347155521952981688190619452852406376494549990454547973791251660536542551107978986138748325050160329979263413954043321736270427233631628475968685527634425277277980225407638040571707152432695158855206328691359502135678815921173170821700613448238752984676028731145400637597451787185356780900759184897141394652369007994121405674022353091777956194205066726727628942394312831790134493699174258856504758662378847480835330268124727984313634464633434519413277372085194952592939424696781801088708071560725081057337148501939141847359281890026258447699546181321065078189000051246980472061798929736419201533182200335813775915692851765040513517)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33649779844097590301696,85080409535713575534448343484636206081,36601258895891119215619,23909718829193849738248,11285538356791257764309948971861605870817874957,34684040540910610682895,232516856279787085195665322746759703951975813833271481130427811797466797741075,2476113429001218344082526770196,23909772878986988360728,32321614270791040504858,3763491271455481050852513190940,256314707179050564649096221,15416493386690639906371913330037793,4120019207563023184390914053154,37191554706249824998436,3773395996563116707419159270437,3763492480676610709047746139174,32026394321216353145896,37486702611429177889834,470287197922664710911759404,459410703171527897864082478,22717170333583424789525594193957935,680637185043761743939122031412482794525744,30506011840789780536690616122512433,3773396000105323967916474635314,252565976928215334293015313978604917812,1911606726310358863196350616630,304684728561435138729612347,422944692818431650386826079716207988673207932297950549309388133436,28558900523671824005096054224491581,51629113404246428964983335126069423524647761702791721740833855,422945697399953502337621731372336010825117217293364736329155777600,422942885233841153212249627701731168561569613718758843456880546881,51628524925955447460556865430387591549626430569834223991428162,51628770125240159304171616338612965708969674497708301273699395,51628377803391831108030970314367490232795781729983153848095812,422944692892006404683719542660476342202587159149568534187800433733,51629113404246429143503635577608498453957219632059304411305030,422940876193436009812821923998699077576150607088788552341909836871,391706724409732243803739208,422944692818431650387718142193916111063953774907707198452853544010,3763492480381408751883483223116,3644650234838908650420291540046,30108185147923100734543,32173968282603196322896,33945143970446965806161,34535439789602838221906,29517817271173190390867,31583672463447323907156,340930363831959589640279125,336094070185633119124132950,319167042135229309839873111,319167042423459685991584856,324003335781555780356019289,355439244482743809409619034,454574999821002981101966427,297423793973223807016080477,3723878398533908715125376586846,3763492480381408787059264885855,35049271596843900279592537636476001,67796956609947007405797159546214552674,10385831787687244639828752843969641,493256788495342665231176810,493257378863210619048629355,4120007120223468589941995541612,4090296556919147956344774661230,4090301392622498481251604567152,4209126711137056274081923863666,4209143638755366494641562391668,115168220277,4129915473879630650048376542327,113023030392,4169524719433412293938318611578,475112864947218479671547004,475123491568991181428036734,106579530879,484794307758040261008233601,489619974782594029768021123,109798790276,51628623005671524557487092855760517986535743686348974927025285,51628623005671524557487092855760517986534563094728257515721862,51628623005671524557487092855760517986532497059392002045940871,51628623005671524557487092855760517994998371997603968826381448,51628623005671524557487092855760517986533677651012719457244297,51628623005671524557487092855760517986533972798917898810070154,51628623005671524557487092855760547711603943944803712278893707,51628623005671524557487092855760517986532792207297181398766732,422941679662461129174934264674390163365509061832956501629709784205,422945697252789027237031238774310212362573703105749080207590331536,422944492049255832994324582302740956490621810568060027574905377938,30255578934535570723988,34682797512225863111829,6302292201365459288327797820334484339318412931700016714904,6302292201365459288327797820314662791580011471751534253211,454574852247070182097589405,2505892906980683546669371757726,2505885652097600298778958632095,422939670229695221677926971346981800058752590770503021410655835299,24795342688717003560105,51628524925955447460556865430387591562927861212552117794280621,422939670695591826495179757167454652611903475921536004988199146672,2060145022143449308805405611185,2416735833167861145145346495666,1904774467147267803964112144543203138146809012028088170098853675246732309633078454,51628623005666408811107370560975660605609276154772027908461751,232514647329971055917240049314240936027324980723250247249290166344761981015224,37192960029468036306106,28383135660400473635421153327521089482080601159511908302806772607584998591,302267467019816075650634945,696973397598874853089400212353379520746690,229723062631075843718976707,2436525944407211570107343934660,264782796933714012697236678,308303831273901288814613703,411048357058066173695497420,277154422952952319775224271699651990736,250569863037254002317148130494045099217,37191446432920582395091,277153449070441320806481346283101099222,85080409565402373451361176314947867874,2047364697973484414159784232609026472023268,279811905220486822755186768686405522662,3763492480676610673863373526248,28883389355890008650011861386040554,102285612267,3723878398533656513547049145580,277153449228916991009379161167478527214,31583672470044662273266,1248192556024252897748193200871352530198125431272707329,24015571418791378763220315990955267,24339961177118137820708011818652933,2416745504574418062178744145158,460609592719251970575701255,29856974723800044570495395517994249,24989077562165678022353925388539146,4159633292952730481638818845964,244588337076039802588686110220977739021,20121962882626636896455767027881231,51628377803392927234258968491556142996420318942247895797503248,392916535835196397548016913,36601637270827585770771,23041728506159402222755218484008212,32173968282603196486933,5174273840196140618334971227265175119138002198,61149356139072222536005628373580256537,24795162489736195118362,34535493832798366831899,36306615475246240863517,33649887725956128478495,305890702469599640033039648,95841588513,3060328028448395935792596391202,2357271184491735884367112213795,307098446130145141824722212,256315296808249004001760549,3050424501049698372588841571627,22717170333585195676965467746669868,4040787420632753455921579234617,1125473186273193690495435806302118689965776031868654909,3733781917667456045622029194559,2069121502376488532258625379062502541661506,51628377803391830171367002209183873012130551943973366549353795,696982703249649489134464017534816590239044,295010370201160965587342664,75529227005228871135702049142757231277619619600500240580482378,37487080986365644445005,1361255759516408360197053730528824851633497,28383000850790494314646257369299551567651327906877877889460577810171467098,422939670229695221677659329735498366266418399342293252422407460189,24096770406033785638477357816878434,696978714185903634628921937929201616295267,6302361055265801686322336205351449517568755284973809210725,277154422952952319775224271699652515175,35126023839124121130346,20447154954256206821151155791467886,914746799889189085788320324952080806712687,25714123101295973877070237177899863084182332897270429345060228,276876482834883922386097543,28383162628575064694128939676828053959903187447068453542995991754886780298,28042438110221288936844,168822178809387606603971444087015478670,696981373615926269470915442552304879703444,232514868293736730234502687092100691681286114243805024383702289978989852661141,3763492480381156550297638573462,37192905966481298560408,85080734113695610434880810926968804763,85080734133492979066594167933251491233,2416720116099134423836301366690,85080734113695610434880810926969329061,28383351372884705603123294414885462609051474394183716474826267118678742438,259947093583189105867265448,24015403004543931401038843736167849,29856974740725743986936139279144362,2357324384901914691888170341804,31288488311733822854574,1238086335986491268133580740015,29856964820279730287453196325000625,301058541308287839143499187,163512731624609156033699744005774742964,1361292982525234388692270779564035243087287,36602375944750834128314,34093618750726335108540,305895130084535885419648446,3892234614885201898028365321664,3793161928547610526922280998338,4143813095423579587,85080734143402544010713867017989526984,461828407020607583086941641,3763492480676610735434146158026,3050424501049698372593137063372,24988522910625383073479552463050189,51628377803391830974226499123183751383581472094092984812213710,4050661917871631396599383659984,3050424501049698372587767829969,18243686561002328203015378067816971579464816085,18243686561005654557808087485114705637470836182,1065681701128784267321395332142932783121537472054203869,24989077562165678022353925388408286,80427868191265314913304215336900892131,422939670229695221677659329733503712768380532210344042161358378468,84415795567535305761764876140239885799,3423140386208716265,1238086335987229873867779773931,304672624974996893535737324,23041728536384761700718761183352301,85080571794990405781694210867874371058,1911609144161998110052523808255]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 19550107151802075012176174088913328896139536825376979969441562754119693055782360738985096329591353512839723155080309428031160018065559503060889230092958581425416765687954280146925282368341255782117955175307036601196396698336502941386255605924826921697575351626910958264456509454353666107980531984149378428882216197122811642168610937805303095472936974352774872718461409496226786630051408203926047797562245825651212195170446024143251475436160786160548158724357005584585478523552367169086664568731480958794338299676850356575102121593481675084674195173998313918082312594390627033189010707883117903709324540911400758185630827213924339071396872124138753023847651188121071255887271345442946573546301387236356563180986708027621864570592264550263788696988546100349488313596677294707209909316643659631251441068673868131790542349298676396227047155647629257412570506775909079290888138414035783764260287798290886722458957467572410750559652996568556362294423005896840941817808968739466872469594514407753143211363814407974538293929578955682491301519920817025904295070318433667801175979417369293616800239451926613246315393321706822717295800110876479572036989611514635166705316450695685715652674962538785087536958373513475244375416938711569094511159076001472335259379016076441243292386704288372857184414417260532714402089303372953261740059439545555410763679267491546814561213626435859507295477833532088715337259106450084545227945246203581811829350243286379084930905109149601400855191073215716958145424712092804913487390949272879656445027267510812004660795370504607019901331898790846996043551255186670646842904514384344709882456863000845687604114910584387348927745423929134451849230069137843722381113001408965099968431553549472862902400014058785188324773466291221284671441390659831265339234248364868152610120850791326646277318329483270698159633121361807712081023798798766016322822893981808033351865746500337315841138189991324806088042705760256489882208617705889848727601659815140229154472218784592435125076493996493502310991656226272753727682547315076984563636530495763172143646425735651908903947999304555692158257228717888657701863253429611628352041757626955209536876425333496342885053442605715279066898899063754219710943110622324377705395234516866462987141021492306737651824558414327324845331430831639170091351048758897238364108407317780403331099583749006255980751047753457505325834645147775307354442408425082189741096977896640040295062376644684891374563192081347126634658777723113678168472422982648677389974227460112231274816391379028529527531973556299711721013608080748872424639223557846468834051760988422541691858507402568082320682972557507906840649030630430584504018931023235553786538511122329788363537085289006375106786320125271386463270067043659276134954496916329137174305734703297606462088201456057207487974576581314327075973199420552497556041697790954962778392644351553455251485987871384023695397223655216217731059666384466308640532674126170548618911012029242936335722840767466396284835244372573025658892296289224070965534049970520676293333299892833084061198277183713594378849452194846810586853716454966540683455427398368213989350470162955540375415888736604462892574747127350546866985728018661152508934115553285520827824166836824702759668042741862404127549868724648866152681926225632883731623895893159422312197787654923556548350024741565576936331018003333787239856926651676715728965140329024763577880107190126219276161413999940398326247611160341095543784957890143159407421076346403359881226772727174957687939592749399207390510379629829613116546088956649058073419456200190747700400249625722157042919758669379037510776893763260775911744052246818076303159226029588468625843066253725767268930544731579160860917951076764316334134630892799565244145638842668286548384359689764904329469685571161036685532)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [455773889440793453876876800,10304662541230549831941871387678211,17525824341162468728607610947966470,261155133526676654541411848,222466703393909317098968586,233349840089919731243095563,24340010752750362402902629859857936,3464769506390290398902472191515028763333116539497288495564265624638995,2227012519653604516969650643044061765899799,20284568800803837126079475362960922,4288337944261762636880856684060,36602447894566155884066,275659882106665202764092964,232516745460883521530793433075416378689459105255224170754572618524871447975491,51629113404246428964983335126069423522229762489609873715009105,28558900518836120726619945607927406,305895129976429699126924911,422939670229695221677659329733504443053970928097708466250244855409,51628377713585842489948648649109339935125795853177415434901106,3050406367162404153156858975859,232516304018736541670239951918586317242349412523451317133815070477866052785780,671437375683057604647930438034640251926948766224063353494144980602,3050387024349290319090063152764,4209198039530868558936199534205,23041778062448813709110373809428094,23041728506159402168703226862933632,479958309151519384916858501,297423794045288006176937606,302264220284781517201020551,238184952586128548187149975,51628990831541923248567201772367121255323582285197259910059674,3464771155711644358245379426381012914478364750581434917377802476361372,24016680558664473913482539632367262,31288416254140858668704,362686601186334227162306210,302267762492004611255801507,35049241881443712377145271124760228,36158464879360094443178,3723878398533872664338930374323,67797524626382444011397843746247808693,3367337155682124784364033808055,24015373314535170207209913720805049,3723878398533818623342425708218,34978125583382422361787,27585225986602111447124855753578173,310725077222146298429937352,2069166696128345225447508863867476994954953,33832128924828120125821589575046859,277153205770623905612335743204943075021,31288488470082826966738,252570520227581842450088018393311909588,4169525931606219190899060119254,13630789516704225927292148277974744,4090301392622498481252409874154,3783299521305122776650427078382,24339961177119318538453712347698929,31560548568029630741587867428132599,11463955215389638143287536035837525282996524907,196735561181581219042491285537764317037,3723878398533818590357076350831,251485055405562098671294321,20284826335851861729320266833139575,3882326258719940343936451811193,32616690140372225660795,37192960029470452225917,35422018535405181605759,3050406367162404153155515979648,51628770170142969743429765124341961580723679514836955267766153,33945143977044304172938,680645826161727554313344410589044968658828,51628598503703995655062865697268470013183650749631643426133902,33649113238778796218255,37340443892473248225168,37340461887071689807761,422939670229695221677659329733503712837707595066157993153233590162,47815762257045511870355,37634745028553745962900,276876482798848542256011157,151133585935835589569189782,459410555597586292834473879,233350725605710460357810072,372357417537512892522469273,297424236767143568129857434,308312390563164690628417435,264782796915679820830971804,251485055405562098671163293,2971186666095715317053902722974,3525789856442185959491767670687,1881896165367509754192568358816,2931588307957733810748174931873,3525804362961725590651708676002,2486073775323033812326495164323,1257893376615922043660958734248,1911606726310196707220949702573,3050430545678742395942117087150,28383270460127983502560941277524793141901434493828243348810522002040723375,28383337879747938220082112463401219648659204768957786431174725124085946288,10385792154261403704605976006793137,29856964834787577992600490628913074,33831970449157917228006705197619123,33832327020622881016240913838643124,20608176124192823071773857920718773,10385831800987052239343518724265910,10385831800987052239343518724790199,20284846158609854566378692655388600,10385792168770284373316627180754874,20040932297552012376965537136318395,24015492190628864643006710911539132,10304702164991035931339861804750781,10142205168611741242949953351456702,80427868161551126159978609706995718079,85080409535713575534448336886492698560,70456386216586847059251190246918002625,500954137036049498684588010755249750546370,152367255374054305724008349510814931680996633024451,128617809089700860333219428829049656055407378110408,1248182324174529051580930222212465619796093981994129353,3138931042638668686165800436755354380098185255366554752970,28485141944798668986325,305890702577699229794441174,15700862646302500179639113743825304249267394524,6866412216730419910959883594036433905282833476157209450464,84416119897857997621231704809455359974,29856974723800044516414816594991079,51629088884306812778013180990094275677728025150867836109232104,295012731564574972803454953,232516856104530973598608845009258619795963035964991240038044501632455387027435,3783299521305122785448399149036,101210036205,696978714916070380360382073191302124804079,28485195987986680092656,10385792179645156549684050672261105,84415795537755828520043395090938599411,84415795537755828520043403888373798900,1257898212318209692665838442488,3773395998924552176819246733305,422940675399761215853760574714145615999789075374222141464847489018,430393531643407235837728764,19797890041790804217986280237176831]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17793640868454615895576814699976520563791350760346364714201153184851920567749623034943269334339996198380063954371292552288627211353283549529774820359963782106961635419509850375444154986129598126968615658945148485990108825382232882123522629027497856604024168619590619979426492236254173760729186554779917584043833815308928025848073528585248382450412424525656503160585800392571701211028386965808695733756973827517128313808246773907691278121245307045978681953023613312765227891381754430124877342479623277550809847072169555452043029784659103650158336383266264365555178062630215191149094623652096509392220011497029595084742190428102296211710236404847613955274329432762148623527754677491585404450484165069165867596556391336887353300832482559377678836606755979579809567182968202637887638615944657092755592355767899677550105480489932549302614021959846888734896560879611258510662062436970490634285811379395594754070324597436010611368313221930627783514552487584446991630170827039549091240622084764181079012899060540212325011794432368480571364313170057968274090915904944864124201403090995453882254776865968577007384279855951134902796889312701032761682673367316860467792148109076741330115622039143133002629066440837687115733026890183580904467554717571164676281269231160914474381185001011817773767849631536495841457738862142501122292298352041956400717904585129387908910002818164790142502539452850734302052059817221963837684336795563949038152626382071979941003158036580553710643372268380450318255781496054995626847496810248051649073931001876400448542622492323056329146140883129199344889375140505224085713436360030983709746365610501013835648428338018041367531350513114197119167209936036461644830848117348675769612010278462934598235046709382057026258304638184136633985841127997913222117185104749583613335066433737652018762514043420398825193850740452031555628036625501786241099999597064623545189814681574201307448484304191465058716032479068083382242352054555860171593216677007542874146947486343524370652144628659677171554499281640377573577555744911985099041040367669060324065752972472199659186866108934263852953842871425690654821435864391188960829953918877188673629023719593120550844544778046684457994373258414206968706651959167690896922698253998487998299773537342119950147283639231468365555688320340772182995249956791644294285998989710425971725817895754165637662857211823473453807173890962929312523404747733989187806471431951432919751206958137363804407832706894066996687681067399029069134927288602094980349106812919190832286138135531762226032742215298598202306875052613772426473880760781192810962744064541231062107189609705787017934154203934603358862725605961533851569130388305010143467154795831147336767529558732504100274670453167638069121833501351999937946520189190406725438550352091889194403379569667314706116683554738578526118630628119316238742183018808826213344734333716654653154300300860206418607916647310656713373517570356458969995208293651145027307470342088354118450349126184110192494845784900952985796664250441535564593594634381597697531813352821192498651955773810264305552487351714114672580276201137864895954608770316394701735795907494941933439500335368883478356498413711189982837224924937034170380817137010523739874613101937483793072025384217666026708463722226017564192272275376971530797938892297510569376757333853579771235893990821731649021202599789551618224098949450216939933667717540535032764203179491809623484848065313877533628174929234416819824804928733572266596889432625923934)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1267796893830737750308275656704,2476177510334213606610425714690,3733781915305984529824146790403,308304569071606643158718477,268410017024282097609381904,37340209683300512241693,422945898463230761621249502800583466005633573377716223645482129515,3763488851832612035582506211437,61151628056158386069895997406646704238,3763492480381246611295070230639,3763488851832612105955277445232,3367308141019678070733075486842,295005647258153567937763451,37634727007558166059133,37488251812312496773247,32322569069099636365440,307100808070002313457342594,20203696714369596246749858442811526,30993245275525609444835444854233223,28383337896203586493140484256345717312891648923542428779971250372641986697,3050424501049698372592063322253,257529684737870812538509454,279811905220486822755186775288039217302,3464772798604608565522025417154691417949309005136968240143865061218461,2525699947904559663630645041310,151133585647605209121986719,2060145019929713888383025191097,28558900518836120726630940724336827,3367314186239072009213235206332,2614665985904472213940546443454,3486193907448908450652113344704,29856974723799454220641849069541578,3723878398533872686337485445324,3050387024349236269293706844367,2773169452988929417928004311251,28383337879747938171012323236784829956701558883852654900061764801747392725,3050356800613450073412544403670,19959772941322317524549829649602775,295010370147117773816502489,340167644717505656339131179111765448331579488380880342444309168664738506348762,305892768649057673128712411,3464771155711570783492544748211915668920444669744163157874831414171869,3464769509202677184624633671029006803856713060431035209465184485021918,3723878398533530359980925163743,84415795567535306647334745246839347427,297424236767143569740568804,233349692191672781339007207,2436499347153718307328715692264,422945094626502501095957646744145097805317300976657692130639517931,51627617520957359417579642508590695977664673027189716107270381,51627617520957359417579637191191766647668198510097946539858158,686227028020463876938708887263749223857985098139682922347878357231,143603999501696873314653446835657863763981892720880,142142497864365970396449762002941580744325960177905,147988504413689582069264501333806712822949690349810,149084630641687759257917329038053985290663721605363,144700125729695050503306274539905136231695923976436,142142497864365970396449826082651640947298042026229,143603999501696873314653510915367923966953974569206,149450006051020484987468186166522995842605622892791,145065501139027776232857131668374146783637825263864,82162260420077715671475944925065759589044232486461070175836410,1176403963917900786194615186423656540058083530992687355,51627617520957359417601423238529667223239331941848266605467900,46051916296549499534347643854290427283168014753727094223371603386642340096,4745373546861244286554859214202844211608285435015371412697435382946049,51627617520957359417579641844382405721372427044510565857892611,51627617520957359952857432257972977695839644023240440007563524,322075130774175000803903949612145481334774253987670370709982518310451135256837,28558900526089675608294316799990023,3723877189607782855722345994508,295006385145924310243318029,28383135660394647724830060820238804797142023155937796084569765573281978638,24015492194255641885658020816918799,308312980876996044913449235,37486108081297682372890,10304583293723303614053386203896094,2466273990020326920764349258015,32616690140372225726752,31732093114755835894049,411052931922660649335396642,85080409377196797426483078911920740643,1822468994720084232015351912741,10385792160306032874743317551552807,145065501139027776232857131668374146807831107672361,23041778053986333115929757148322090,278653097310181427519991249493280228037344717178186980716267957656380611172656,29856974723800044570495393638947124,9024387426292149115675112204876121785485342576423749032246,149084630641687759258036191836959074606064405485884,32026574465197689411901,3763492480381408787072150280514,22717170333583424789534391629158723,36601366995456180787536,304674101705382885290842455,3644649027684030510063299107160,24015492136224988880823779756382554,85080734143402544896157597950016788827,10385831793732464303987615941826908,3525793483219698919139366246750,15659882301934312215355111972313445,502931884887518183662229864,30830530399284500387288126004828524,28383162633512583462568833732566887598872778222482964923806318174886336877,36749301304219057396078,10304702135968403554446448228342129,85080734143368687593267697174912047475,422939670229695221677659346071045820376018799340967947528540952948,1257898209957026416042617641333,275659882034475649077090679,3763492480381156550302202993017,297423793973223808626891130,162183666145628870042725544627421124991,15603764202901139814019304449329284086561117046417427165217268970218958658874421713286,233350430385732287898360201,28485141944798668757389,37340155633507915405710,28485069849815329577359,372356974671531139325008272,372358007833314454061357457,454574852247034997724977554,2446402867910741228296811518355,2931588309728621241824291494293,28383270470007238369005657657373384561283864311886320674826054905189800342,422945898267209031056001629639017718011931861283325042040640018839,3644649025912980940604503005592,10385792179652536075982462998845849,10029572805185268026303215689727808868493059442184670091674,10304662541229516724192953669786011,10385792185695245847936828789332380,20203696703488673520364641367890333,51627617520957359417579642508590507801106704796675935721265566,22798626846204369433636498041346463,85080409446521439331226377345578441120,85080409535653122159773757137777596833,71786750255154611560057517348058438050,84415795567515961472821514555293178275,6032471215236896417600184912632752572281932439289575807396,422944692965572178783311776807629222016323235772507138558623390118,1257893376614931234149139487144,28383135660399669823087096873278369390413689537554123266604757560642148778,506867031272452418343504959695673929342588055527728188071589648812,51627617520957360042103971854003822643744469764515838749252015,28383135660396857411781447885535255185303084479310048981640191740789299634,203122561970175622865885620,307091953344616541686766006,307090182457185464495020472,31288488529444641348026,232516304018736541670239942932908607891895121643664605442007841214763648063932,29856974740725743986920746115439038,1904773562742534361961409200751749398347059424246306677823298935822807325392411074,301051014171944261736044997,19797979183146072394007623774640582,1350391977564850358819770592486573798496713,236973665295006919366973898,51627617520957359417601431215439243751796361781787909903555019,29856974740725743986942751649831372,3464738239794538258274102569713031269451770287978827960315100702087630,9024387426292149115675112204876121785485072290073067559376,3723878398533872721526152501714,51628696565457486120152294056417850926444757644281577091799507,210377887775294474031667669,1101550599175946048341196533011340173444645951165176278,109625290537870519554120621264927326246374191569374,307100955878227854523046368,180784176036588914836150370941794523618,28383378326251564064238232633577828806739319782838394638788152689738291688,304684285605361614123309545,307103759549111285078333932,233348511491934867213949422,1633520203991203492749241836497716188191220,259947093583189105867463157,20852704107493563295112960751704568,251482546468226288100481530,1383072376095821095820731851205713735784958,295006385127916516320352767]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 349276279761561250263472209627457613214774932058785708787538207687489627594707947434224505010194243083178343900935707324261932925034194711806067550777384988671032853805935400336397517267545836009999241479508390263179183967876600716115553757355859730625962620492365520204995354118602824763042483241217132268380962433125534645543962499245407709721931462498786405149395997210342633720767372954993018564726305343166403949464559297054443136811541509542770967846102202310125561403921624942048318741592726621639633375556975203820051340622623461417570783082065032823908164657927470360562884797042385087091776982068752179669243060936762410582212007900133552352131058476658160015023956764794047678040459298554946251451605154539540944705778420086926021540899681880217816783632140850895878701752677381246511361197286555490642519435774696748127510199207151212417444093531935745306124566919650306967615204898270093548070710004571407863213475940374194567983040233011789923845018073291450263035125710053727318482982453527641880124027144809386140055798139259743530606685743751627241019059461512471896106748326710393594955027425974683555159648113338242259985914050211825200159149548873562948984320873243625633558178411588763761131676304243757477016665083015402161648973355512456269864151833506393454498237032495515841699219071675137106866723454170902126552318628644143419299403679844464560883423646369007655312934040139262484186754132869019088761736771630648682701285488496773080926262597119228877399914223324418876313756871185825533961623996655019505803047093260694063893621585010020128417758400713543886336755382628380966509563264047785614935134829045936793313754777286538426420303887868161159096905533325022747031619423556745802958660887719923832748649799381087549765855831386915191881774144841360020462983853997116849908981156493805664100941984962869317535000658911945052259213022621798710114943488185163941703836593104622412730028328523715513853890980575016632093583741274061823080915842751103722407366836535373608284175370530588373842814528596590622929951516522862410866632317413952749385694754472943226324706997703255046377723736356839930911346157479952472426961664164850028265103996716148689334476241122963495796004042341912912018162858880246201238373916183447309979733793231151764771129777118930709700914326828373115983736835261219912560866050633303889198282701425601375130922785956762005054666739664296172554390857378782014832634665098031316433187921299307834628575694231057479105643649175616468789843164751079514314579462190810224692484000654963838525697598000360778409450930323598047165941873422241712385199276469457986888548557345602830722772946017118068117808013709218917587469377054521947645220933874996195899826784155689445044212415696973390929107734737152582433304622688143917085121188977799305157973095386661645793446905006401560075939850088595495685702201709731095594934221272268032572361147305894599901100703772079752616219151451323188176273152897546501825703569156524963871967576378018603088891187575598032458512905315568042695081433589939508448922259106904498528625528635637761104452562259385054938996317215458788857914188801909458693065667734947034051983986609400518138492973147531383716397323724677888692640470908030825372248931780497297300629894216603591546893399573489735824762192550475417988023846763303984806912960862425302081274866093570291540902704122040480181812702608728529390292083547500950498111967060274266863550905886178506409165387019264894125617513363476575227722578393688502265724485780808611789004001647727851787192213446947224810507981282143219795799874289227316009511999194674310581728663093426163560214556671786110663227229216201035522273328786911435314356581920196919244017730411832593899206)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [760330523172700768516231968231474009148196656613071374,51628696565448350976639181354817321046425496263967609034545882,307098446670588099741784796,15416493386689754300513593473178335,9342835202959152623156926064956543646026077151623241964260,478745840692228314718411493,80427868161551126159978603109925952230,24340010752750362258767647353641705,51628377713585842489948646655267415573931705741468613383461677,83085918475215905487503445102160288561,696981373615975810048128034555024592476979,1633459053337307130632313672755459929152309,275659882034579008539761522,165507384944386073441750008495074450306,422944692769391784309840181532899584029362498320001776102353050581,51627617520957361157179352711605824112045338388272908648324083,51629113311440707567191638402175371102852452076164399773293559,676473184009340588276437847047708890369789881089643293509390021717775482360740401191615228737255892982783]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 391265246245586972900473291159659994532490357459801385333227076506937748850443716935326494373184474503622908806570026423015957836999092101678116214935688079429455008783628710236921885727581290969268689493008787074531004666158648219639317330086171077022126073666384949269720200171420839566348441422351431420921268047586113061937128407030543798574973968586065598757900768366243447343815903371734552927722023203938562816407871483021647232623940564040360368209666688021851153963455369231813938248150417174054850579818496044110148435933365592206107861197700229505636498424668011463892153215993356431289395849158851019817423892399436501980740639339469970632126316553910074876657947355240651847726580090049272331779154947545861540868516572744372980553303712492110788617091609611350643788823931609231146584663695777244961396396575327808745808474596821214745185184677018997435430870355280654484081613171278863731278974886636628989161328587465947463713681808660038489782923500713066822472279158114741179331087388844172661055551786159080192706084290218411194299285327567497198549533863560464034400861726526579764605684848202758435400298997294154187903956995700906890260071769531486132554229112762585509260014891705518997164938724357599676719161332883494223184386668399482062276730714570307224988087815778581963789821259723133954136448945332388285642694944606862760865468140400783746399786977634592002900031179550578062460703870645124591193398056242972339498165011442370271624180980547439739183127643339627637173452813075381163178603278833961247966276127826733751855809133919514326744341054619677402293988924583555548645161435799217800639435826744548824098977337611581771278445378403128646664693462390143934506759775656104804584832572324158422840550169714008392797536564654807569620950609983974926807204047951157770715973400637822855167777903980281828133909637325675013191616797146130186080541672322569063046537718416425573145380518421418183224934937457636035414291932232716780240306309764527013399396506750267016534537714766121943466310273127665173463506350675076291114333820699265853190640038407727940071546655924957117170143996218931293799277810255718375235638726879405063439149595242827806258226857947844556703975692514110287282516158219787969314555906472453830285553009305529759982372688833518287398475175809856532498186535482511101221306075672182351119488599148937966330957674479126232466048039178535657274347452131326799102375945375065890349154622913147982157361094515636240943581373409460097852952495389181927769342145460069800194194973161630015803196478023687814737864386714080704720327893895787818633654076363426773558662995586543456167500480261639963051976815281487784842517812236784824564810835678906927963434364148220363444248349476146191106916546247467552560456177349428683367790716452663930356739896927787950369504923114124742026)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3464762924773967288593622209105636114012842417706808419692615105420381,198284497220412425254902881,51629088884306812644192375580521945856335905662445581967465578,84415146381855834886761147115072167022,20527710124412284532313448245927025,307091952876231185323957362,769322778486994542031715015400454691041424073823788160,422939670229695221677659329733503712867415735353174464153287924865,252573765531994518640525823140569554051,10421538441719040612388050029858603770456521618486660832393,37488323869906534702218,3723878398533872699523302988939,23041728506160583048569716004265100,10304702164991035066639934303804557,29856974723799011120373950611496078,3763492480381246631096749005967,167502525319324692124102191981284433042,303468865865216715614100627,297423793991242609478179990,2525699947904433569438148828311,3723878398533818643129607953564,1047163324440134315857146438546405416217105948452795866018700350725548627574914539328762191006,49820670418668881638143401525608998435285326770154361905618082,422945898120044559610815681519571755007899022513193975567634308259,1350402616338675437877422097699664854391977,355440572648317116497337514,383168100681519850050100724655469582035296243514383551,168167626293144642125332160143993216192,3525789855851890149130914536642,29856974723799454148540266781777092,85080409535653122159773757138315386058,32026880723170248694987,31140950614475461434572,299844891680778949317237965,2476177509301538271429877996751,252570520227581842450250189771271707856,2159214074766471047253793873106,2971186667128732985183248456916,28383391822678336274806757919981146797630891602230879497646549546109934806,11463971525015604961075419038597934931726736600,308304569089632041884654809,3723877190198438969443599293659,279289906697023172663287005,422945094626502501095957646744145016527111574103173130034613755102,2060165573882382726713707863263,10304702155317857622291826936683744,295006385127916516319829217,305892915628477941418532074,85080409565408418376039506800398015725,41966082459249485772231174849220156068291977842698487014680064341779291379,33832327020622881016240913838120180,3723869934872201469844639751413,85080734143383199721572292067951680758,232514647397403838100439179894120981574049736826559222216950615847103867821314,304682955638128525574446339,34156647478486546852604745595624708,3464721778521663255983385095372378595094001044049991561099167512567050,92812847848550838762295023459019983133820537183501,373576822332854843019664654,15659872394787220599589610325220633,422945898267164122398842122088375784497001908532568421277023771930,37634745028553745440027,51629137924164120397253667663076523161207389623144391325949213,308312390509119293929659679,93911471983275700931605833207752389645137579580864,459410260233473144847769025,769322778486994542031714985647581344505833833641713137,769333375756544063153668062260932575540307569340227067,914764083179914979724602936632134522543615]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19148539580341399844456514868892132750152049147863089451222834477896222508150143394033883975200303895259861618203888987696314880113111301209426403388420977565412103546314398664175648418452892473788088261730389674363978281512216699686223548354456099914986897908747779057346905166950355855402794527265721877241657745062954850726847842060643655500320813010073173853032036790837818223824965060035115442365223141586679249629635993077414171164400285517822579102430423309867157768875538785558676999039828654807397329955079739572046552643440257252223268057177926236891818230775024666049709789656390912253705797730128297405849366491555044772430936442238948780447327366872438093645585387952383042685075488986875158658826178968547025477713620233430672751343623852833275515954244471345793577928004427191807133963359651791097587964914147174362475867706318097771660332506948655047614253350247696227884497398831975025929385367862052130306951803364663094783974835826120606703658675940344913384579009549778026430033710220885423504218429676917201500518324633779154256691190438472312791084955632021447326040692195942236795671905834173209116143091173830220407346822582727151694440776506312100489993409728975699996008962286279727085906437495277589843237772978673203432037248987676553997710634019614024398061209950287793011869610781398610020345478319825671864130016706318560543842969259637532465955933817608004398627433784630344840676857375228376075922153481022540046331447441206464577750769328363634355469867470009989079558971032016754701373889589398378439826430892520154950940802462975423864763451918169627563579070990819935239068839034672969497883495899403168211384261264993586454930400636778601866967193062763790077594602161987601479522211860194000624731619981277175925667668303151678461553354479673741783231287033595401794122686426862218053031883764357562631023631679750275012594637662310258227348499225963634447097259140100946973602386062629820151590428441151957670976371866484824195388735325740463318003106056426967381797601245904407118047325556180502037323411125509895756990799246992269140722273791073837697096913991744263954667103440023145096551502052413886712804743397060468819093746505258846894107570604302718891854095888185090260100994595023188843523353501151955544542701518753447272028952799664499296288633528316769137678932843863257467796425113017828314997026671190307273810445782144038417012328881649324680256403334427867110398340848248417348157005001150724781797160151813020595231266414958089937772849489648183007135777829563931941951999110754772546446881383185927786360493665792494461954522427602379638378875513182874395304627723413829230482506033479544957868123126640168722113727791846769962651365343493103676865873162020439542464312686439497808153883170642728491842861477511605185137782616134107283463192546247876572052369811540513769536379787046300320863116898232621585852703081438581656282609894598377175091774410363457229519821778708815743870588205351151617783422259726311946191944293866516363272006358674727567627603752653366672650333522038125609188868301445549493609245769205422534010093668095051579076255212897616)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [290177175950145438522711567,30107896884559181422096,33650104151658129169937,217631442927400348351372819,34535439787401395215892,78947133716424262745287211595421958587765592615727946772127259,78143664694294767607516230549251377286504491118836550354476572,82161009804942243296371135780104283792809998603293532442730014,79750602738553757883058192641592539889026694112619343189777951,28383000809649465393015889603870821558893549587665269567714710748919012896,5513815960464338483056230805752386794650663144871883462332330502037027,3090491791108127271884762034079492678365830722641282094119699073856924696642199076,79750602738553757883058192641592539889026694112619346143125032,2159214072700399679998520630828,36602159508052907957806,340173277405335086476747502923294991915867174460380213192201549485364453613111,3763492480381300654498920668728,28383000809649465393015889603246346237517779387022579158589140629605981754,2466273990020272877568820813436,3464721778521663255983384961333776518171330457579157262998649012625027,28383000809649465393015889603246319014931346606717857638210669510630973060,28383000809649465393015889603246297236858403125190806462129502871410056837,46051916347565163253020674498073729279657653262621958935596716498992668295,81960142549409869511928390518561638473545846319731686143073928,78746266460891888960844466333879313268501440332166100472471177,79750602738553757883058192641592539895077817203280345994534538,81357540782812748158600154733933702497600020197063138829835916,80554071760683253020829173687763121196338918700171742412185230,81960142549409869511928390518561638478381549670256592972848783,79549735483021384098615447380049894574598245179582403719896720,78947133716424262745287211595421958598652419056913856406658705,646734919404947560409392837389697658465157115760100401110666092178,3464721778521663255983384961333779176627361646327863481240083044114067,3464721778521663255983384961333779176627361618521388840313515894283924,38874100146902976914088528401305617355284491653986334723134453564551732886,3464721778521663255983384961333776518171320567359831044955956219879064,3464721778521663255983384961399118044347841607130341332874493764738713,177062675881594737212127201880448041694021452146234700583022962122854842907440428261449370,18700092838613888963460553463061592747614617911668129784474309658346461410417363721886,28383000809649465393015889603246297236859538920311898330254418931511238303,34015270718762420007734460274262558769651605348316571019228050944619880097,422939670229695221677659297037814840946420798336539176588723789474,343786147924092104629119377634146141884222628177349569689912158217384327519908,34156746505225290970786595963870885,34535439787402737393318,3990495046408524384832395892192305287121255782648322247344638338997929,297424236713100378507419307,3733773453414660228882807430828,9710661069704758801100518479009996896755984208786097610414,75109576449606548619027552336482541235,30586943388243852857990029369286324,6302292208307859696376022058180933775741770473622472138463,28383000809649465393015889603246297236860269443617003872794404442152771296,340167645135425973522132784352624644742031864813794969817607514732591191301861,6302292201365459288323809406160539339663965153542446423795,85080409535653122159773765935213780724,4238857826918198045750607126263,3050356800613450082207563685625,3464771155711448183839043805948731189530131695641307776718970476207997,307090181988668166737665926,3464771155711448183848543834222103841576869192060111766809765555380126,80427462265710591894134854330459234228,173989768273898235862652956970934011069015099304602636957252813158844879342535681610478960379460878359028302307256051716638810111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 439461159012726977213668085922450964759013749992509649669447734978424285076111753086897537783104935352213117503834003119179563189337258374320536326609163490919420548831524638662003027174442475144246102507147256321261051516000200426550434490238633705127894676572015917203590234051064821046071642593948025504950598478387749066937135492752857243602889852458949251981173058768391968196716618542287097206365668741979042411605988129433939291646422241937560810642240085160385917310302578131536310643895982976916663833171793400642187631773655971646494347030220356097802366652313855701320559023987001436087464507604763443493885631595532926613833684403874091973652851904397261303656952198917343742151140725635621804666195684129961649097304065381208762706859386662738507951988081946545476975990866711536499935119039441562347814791011178336105601368290096728030147472482233961005193715651062144253798517937299989616180434136883177389396614093300401249700655783130493884529197041329057090117954218897451641396515575874012727656353126949165437340448027947191072838756042709904322067996264880748010467689472239796564218404053948120564571569210058924700157214549669654022256739457880685528210544684565672889002689484759011712361517379812618191570571236758719249636840446079397528406508050282374238808998106059383097345300355896061590841658226691598618912832449487353007767553383114658433933553710346381345397096351742670604523096887766006673955811646082930032633116990178148457143996404129776727209701067437180926464939750560085510739517160313883541091662712608784975561620978245269725770644756925241795459085418121227544650666137472500123351329158640084955154314756289093483660512853606472820112499663169152617164011191627683022838115677815289561665616508417119712691121813535344533951172058025779897599127340435046238049136079951600224829866987967811233099577428389944529339130439040145560936753978812002272412637106853122139065359281418516773736014017474047045447576306961943894072974494278737998393602959536576918957073749858371432144910676367211549362259774887750688506383066741126584148419698031082182038850953715132947115644144055605530520177460514822257229302627019163828541118017479012315018447337513109855798389146336359186755500541654177896065103680810939091788742921811272790723641145705167035629437078996002770477330262540651742597850292786743773836870244105319020506113533004855780623712402794225046241301145612072358992782841407303036464485329502544691871004956102610932648103009687202873250980488426451951264919864120717975473421738317135437300717593582481163712787506590933619237910727348890779472765918298867850131859962819406333390232401376554684326012799143896927902822827048912829762836249040297769058530218866482113153508290761624025795449095602460636876402165208901995460543686334093287170706436285156904676143882468088167067468312530682288020905939442215217164078020284845975685272346985302437799349722329128504996419623610113960229319522497935363958707756973491466424672552442079821714001354218216560530059611484468095044398649478359308307376802808174358722323199305083046651252658318450623741)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2786699488504505028417515543947632573774783893179434706470515093384105606352117866,51629113491050126907811221569012441464874403825886632709890268,51629113404235466498408654824965019908461266259172027453055198,203122856667808811686568159,24339961177118580614623372737945824,51628377713586208043845619372100558257563593662728617801982190,51628524925955447460556865430387591549628349031217889784799471,51628524925955447460556865430387591549626282995881634315018480,51628524925955447460556865430387591558092157934093601095459057,51628524925955447460556865430387591549628939327028248490451187,34093528557769791250680,32322316867520503619833,422944692965572178783311776807629222016313560971749311962668245242,37634672962161467302139,301058836402119036642304252,3644649025913052998198540935421,34156647478486546852598143961932030,20528215268028023045654385540899072,3464721778521663255983384961410012397325872752400545565496676462141698,85080734054259980406329507454762230019,164842852383184686497463024529152024836,41525058277018443173431091665441283192854879694870631493188659109444755717,41966082510265149490859299027605713868946116668337524257428293912266678534,301058836456188620181381383,3050356800170584100454366060814,51628377713585842489948644659153514707870637561817439356363051,51628377713585842489948648649352827902500524396717922001002907,29856974740725743986933940524130717,28383081740506536290983324201311035529958171873173775392831589404590383521,233348511491934881980129699,422939670842711398418305087569855967218346458537144079806052606375,3464721783744873967837254290685910086596829059714548968306328378712506,51628377713585842489948648649109339935125795853186213675966949,34387865828215995048422,28383337859994651354631519459103992740570880867541553931475818092325937656,28383418739834652806550903460149253800792454352751443437866472571443519999]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 123690160954982537682757368303334346936575350661700462402279302427494274760529307806117892378399429984631130880124917672808217275360320020210247138229866269064113263345378129079131982124029597127597245957421754921015901124847767057258269111693313245516022466211139196945972979253609681435888834498307325838537730489594296933029659773001625688451462514093456314784493998742879125507813336468642908584281255060772315947257367711462504615841806655914128969757189334580429485409948133362588040471754283230602860390606863857395967598950073595454115837959968045504941904743427466551923025242609676338713903606701534434509874890893231905917879028017979202922037597544880441836671151285495517393107491277106671100427238534338397355799478911365757974202822686363397707081156861156718716264751193286499176716664308589233820842978380872270651426755022557020583675477978473095007215173075613373436495000629632463521620491060938295392670006083534308985646998488472895848911787424181384478565641659363476820673809812921779698458801174678873125466554920922479768623796468135073216681228018095262533675478828842200881809245104691165055252067859063630154667242804743777274154861637465620914334691699118012031061035032408414048821602565831389534059863709487197180490869799092904952277977340541565307543678797375538115956672724845466906573860582047556931662740359658444691560259538546576620903802499394460837891097214644256779496275221587271616405284708002740171659313692763173877281952483219162562257768475791104059862497515447089021828097627140735259408850891540062006280291275333662526378186204215919508142687147248455206600234802315910121746997458899547605084918967314194122566875716763922843440026416803501765001049874514867641185954825708114103835358478694279399076969882773390905417742096510334595017261351253822819915805722435842816608599032657546978190053053608723721337371773304123074750690892444084061198399340267354970330066435808472913622852299980244495567410202147950855662956665495521882994566959330467687181715308192378903134002770676020844996757617954295680937646368237721627629216924215582605545617550735038818291093057561061278418789630980417942070801289425279600670274985001394055398942562563535318632219897713418991194226431021968834298459329379381597503461863479770597035288833484298486985584012296515153323129375966326406692541569966393957817618972237214644548690996034956236466126052946833666453980258207107360346810924441602591914413869429586884618985272477931302829366270709626556589215977680181908012320748401787502644900791156141166806070934962042676154226873736868117293864042159520486057411947166410671111827099472133741091558529328879906354932512597517431833179098701960799127673485033762950827099788317141875196136061756125844016309343567169981174345995089453769288222237371037356071575636939668818185105052091580341305618663476210317109003559447525264918474403765824909839804077437278247365404977423196823111341814092232087551003721439147308131366752829043170133224402272708841525584872124)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6302292201365459288323809649549479972549535626608571228742,33832178438796863478068328027955783,46051916347565163253020674498073647599259979007611021088889656998768714319,305895129976414305964139088,84415795418963151149918903067333927505,28485069834420552442452,6302310171625420832587507987107860296584879300354334171735,430394269459054414750065241,6302322144247012275083873639619203855777532384278939607664,51629088923230987401666577946538692322587950518738352633979507,6302292201365459288323809406160571979480214800677429060323,85080896392775852466333774888106894055,196963194955544254194219154379097183528981560620861516846923250391339465230564144830653163,5621571819771138092409750304940630809807463670296706451783041082630959,6302379014197608965354848766041606809294672079180884878128,2971186667128732985179490132785,422940675326168498971617917173119937589361099591829757628482233138,51628990822562457322719499779530775276361544410200911491015476,696981374102783342633197795423546388783925,28383270479881873018809010340771798269146916073460727183101812161016931126,51628990831543750571743108234921428491526752447537500325847864,25680894418056071521082,2608796702642008366179418944485055383747953733461442149431157109822890860069430078,51628990822562457322610605434107420492334952294752101781119807,277154422952948692408208216586257212226,32174923050122514113350,6302292212327792058532919083139284248494591107197683802951,9168649468946111891971136759833416,1372170049047750791884204135826368354394955,32470161148235592409933,28558900526093807769041019041915727,33507709397909322960942432741172048,297423793991242603572077393,51628377773451141985966061877586450819781935644329895857136467,2505856634630960251152500368212,302259940063625287484908374,2816342263349257974445949716109856678185242791977863163589783140277706694626714461,30586745259802043801457001245647713,20690216989249354899680421005206370,9655496677275328908412272786711398,51629113404235466498408654824965019895161901597650434420122603,3464731657776210893735318488331542155166561404302715119536723117646831,1399409922909314256465945662142681466840048,343786147924092104629119377634146141884224623317585866277896985385271538131958,459410703171459715525682169,207406860680727151558167426819977704877082048016485673259065732244483549341113157596128255]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 42628733317061441032007719087074773303741307568127671730900930659094915398365923266532326099683767889197079825591473333179183588802678613073161497168780784655373179454614762151967848593693642663389518104423978490881717091987152699067447891830172841287000156508515011802410826341571104625921412724244319492765895995466627516036916993448578825606766287430743195028155003840792711286586406872295609123556491196991102031622827453351860274982953018503838463377828385637865844677412410183304178561969223628689380358758172708390190279335704167944389219848993939881941359772903710965660058657737270042810226107794228822221620557117432491172323406422977955506536187194755288601875558874555439792767533612009559408295301561284443856310538319167624348793445093377511493872259229720028313056331730573724878607016473063077052323466539054376900177963186966605083565322657404264599928465359149744335754981019146479078644480512257398059949292669797245153886342333978660320315355061684651419712385581577917240316472567583704558656330445424465525856525450607843399144751899123895028834099172464674168232024803444062987739387854420367089461638494527785971045137994840589669842252465320740737340579471597679729486790615628562089355642691895658945557634913882524334312523955406173324215074563575978810163734347716036028702212994188049540282633544248900268921727718776957168664799474345498276300890929679964604810532119727113684927903315507382457580932950950815919135547661149085082399241141473551935927932399891201503594585785039363385636124012381917132221367499550688350518623641590980200239062326985848338971660088653780606157126196148857122350287733070870820796301081532259546459997064319334234968529528055945583913088196855323201284235355462361016451106428600723833729742513617027879208646830895324646581562865421974792796787132904042920034171021404433715204661199291451985958777835042521282581824438952983764001151173074070700321746757848962637345075874887301480336562256181110178368111725095883898560971934912648948882107103740299702708613531148337733742103947336476646016790587086237863170616109227489364772423620468788683889507448627416918149752900566469768892994045850887546087101241241593327807077034621229573721795636938236305913558798907604850465933553930092352236091379715787777854334750045591188789831661869900271990761282530602775496113607342472894445157504685349243411010272935536875198451212088969599877090033435125245899717285275989384532106275908648684738969690843416436505311437643539106763219055883171505238669609026140663452747251373569291940556476662859512194484054888529953127176589727876064848147000251489882857178091657374649868074837532177537459212256734243684827944655616749891621846610541611775605034964332869929590363269251281545499663262782432096614869421755560137331386947839160723799076777449159577625813628652815171734443250873378413766551221916228020877510951052172866864075843633953458595611961728182318051149258022833545594287297680026668065408351389238488781281133825380521)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [686227028780656505421112097771074314092508726606818681247736177677,24990186837438907637260388366165053,6302292201365459288323809162732008804480088334896749880382,6302292201365459288323809162731995503934096681410375722047,10304702155311216668300309454005314,422945295886076883162132166177088813087841120916273320629150065791,2942324061188304371790557397726231041905227990433950262407253867922532389287666865,84416120056309486946716135049552241908,6302292201365459288323809325030900923876403509900707046665,3464721778521663255983384961399123361584293752622524660386585692120338,286549955661304589926704403,310731423965091317998462228,51628745635250732758074453938313751536855932290607011063047445,6302292207212224155557592544501987041847619477315379438870,6302337110022663413706378273497858795852636605969373504791,20203696699860567391509100359099672,51629137969072777556761218305010038093578434740852182320850201,20528215253519584936564141585769754,51629137924164120397253667663076523163625683984231418704602395,422940876193436010179089395809132929517817660681521055603210233116,340173277405335086476747502923294991915867174460380213192201549485364453745949,769334106507362728605127164106982057108892599486686518,10385792160301605530040641994401080,51628745623277015218831699055200512623619604581320869721580857,36750094003724708783418,29856974740725743968921741038101819,499305107032317927720133951,28383337868228401173296585574656791820680214615955881030706305482490291520,307091952930256799403353409,6302376021042255711665672284914881282678892366746121872706,9168649464109965747533065617319281,769333741131953395879397613182142673360716107687044478,3464762923367724812463884181403933109405335828731089938909923586254209,5675491713105439371999084335114680042068587223550303350770867819685260,17850659869129711178021373298779562,769334106507460733914809048856550601056201936060458473,28383418785919829017863253251588959724750505367181912311219133089104438765,10385792179645156513637660393416174,28383418764523448713355511194205479015602529568301133816694940851661874673,28383418749713907893624086045689213405273026051845367870229441736317773305,92084059582593752066807823697722768689281918379518,1904778991159338920463038633058441282069759098617480947209540003343233743150327295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2819092190909696507725362625266939376655759796800956753152985670345032120295860873606770589856476004391746826258369783861182546394856825023438618193748550390847119052106742752144628360152301479250957573506691020659947204288277388038509173472927065267988142744649373466641615697196802019903694745108599747150298789925265696524589669798040377121796772695636160619680687612584525012291824942832527933036052536450847990889350393778068477631708472465739746030359155448694485687103869090056431330139292143187898381677177222200607131045668458022889219285175661637514543371028633858345596427190321267153918765399475599394017778707933076410798899207366650825884659711650336679227898918405864104799097682354505091204204800077753674417599802317404416428929970624888667313108755856900403023822662008609973375715761601639423719370796311854227179613474877373121476400916797074880830597036997363949329308501903565059842563772998584034752367891332419353370251324618388723889924817205384098418965254895355417006193039275898359333359142929916394357422285214715186661922404472389954846083787712955961486868011135252897325090929734293910377077517328338429636892394034395058266725454727414578906544801627281201115473325753916840895943006924606359548197779577035734116176318462734996600998600417872658074260941100545413544756999951081448363473448879654659560267323352075093137294453005161787016259408360268499878578518286290654029831809023179009887354117614623056252814103481868590489982524703151081592735200146462789729907426687239226362193354803190260363180201012787124885318444120183469840234979207382962001912078296801117572579959605616165886041075071719311829100806521970578827092426131908792924461307362923314922464280330351823066925719736804551708250097204564129799974175127046229385301864095584425432078325608536469599767159501651286719959034883235051015098294305321832012906263385090672799126021146922939944644553213983319404447238638773233718109807749143651866356672567345546388067526442916446632534260412116577648221134557574853429732746318900517286128932871907450636049686300301740231169869110005101297518183167780680291756031175655661321757626013010899663990461817860587061031910024656213606870929380645916717998597941707964068416943698704825076869931791968165379675413494758921770501832934557333411349100784768534852768870453319454173402159693717909880235707327232614906968346215772302536586468432851017661988549594366063888985875419471411133670770146519373917736795325773301787307512519356885383512334232399549246409566315024139566600646642947172478696051936621507344433373568782284570107225144306953719886996076209688027581262913247607511946458553429925388208610210464331244511869770361714753144082406843155413083417746370429364504690534280452066055907229583788799775799965411157648773281584944870544590782182107583380473302371952741878121072041813546907816343761768434254184433516839003260557264934186142667603992672402189913645342614415940651651722897795933075641734853446776971713947297667542219378523390664)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1372130168962691717502977802244880023627309,769334106507362728605127164103348933681771217818134471,3464754697251131633725906246274060607920952638727672909445094413084618,769322778486994542031714985653625973603860800026879947,1154342810264981665994936570869300276963277,41525058277018443173431091665441283192854879665140722276917395033005402062,3464762923367724752599680856275898816613695028638132326167364758841295,28383391812805911655257734679579443317943751480472515540746616034051925968,23319494968650467420114,46773717442731091771663782874647922103297640277984,28383391779887985655908110156614348300061326377998484434514638328734951423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 61627284783492703043360100047065838896589259178382941817336436375652508449041928552216695387709373236783040551008678570432651343084659401785712090389949411605532468671176313188079462217876351796081218130348598773805479782643697566147397001431361612087418808918063085246594509350059084211523052402216416924990451543719627914089218286315102387764726002862806170043852860886174161497260526703431100555969517078674617825476795748697125208660916206457692148967829727757861667618565204919357443924387105914631996237952273005317115537700760870710987512995929683336383511073871756857593836979607993192247680506631747503988869243015986482218755583929342615760575234852780311764075768480960902822872061359051246192707088289151242446475183448767202830958926376164587479375393152414325160031748863476453724125988588544515830241932494663165544241296946530846976609108502992409019294500926268286576240550400749265418470145936928532433785155113524026151180035357679506903500644570362197948836990941174788294930265517323124470538027656559044697637544538011782926016052679375271620688065530419764205904764023180920423842181142759327950286028658073506144206027049733657003441932269099792371954204883271390026249105722266661868146791904731183718125955314340254435465527194181587846635936545783544877430336503866126127022237021205520965303719617905232067739065900318335390572677423314207782671749092871710191347161282350864101341823377647290925810901744013977192569910734891894355260023243544555345724063808241475248719036017750461929886496137898525058472117134125244352183699252742108276473674721940076136789106701958421468315795699856452497815384714951622809249462566527220355655742135518748885001001329653490886976780060706112762284698448881141057618908516514155274706807889975807286308063258131245033066361986852989862940491450021991498280229103316614457519843021954327720306991302920333560511927124636845177118592826705600766464573055546462552913447774785579601757334029440395793362898575533364233449135252474818643001662889411376808900558927708503338726429191953583665783364361933190873066455882662509625267256726803442460985848701399801136033821752399725776807675767191984542388117233209564197641693641448025079592469163193284886988299110750566316592028418260312400280615583685324812429794155090230484109561936606791772603413487246497377555564374476441717627424280105006249188637854696957121676378602476043657127815996699865951128665900581113229663400322614367825208490529286557867999828122441807375812794342544611741310565195886927737423735475759907599371685809493724474513992764393049758544226697532627005272284350450661356641354304654709483378570499129495860808784609777637576283927061519602791034798789606131188236102239960831012075887609050489290070189105701796925068837004719328731180817885002961346983395184260223593056231692583128667384274130937)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28383337896205996875686945184967700487913230739724985821933279872204318741,769322778486994542031715015400454691041426272847047018,3070237586602510439711037303148,51628966284663543373078252423650354044357207206259250355448173,51629113404246428964983335126069423522223564095284969246992753,6302292201365459288327797820314661578226684963294008486258,51628377788416918752234507759505395764320925704477941240867188,51628377713586208043845619372100597871638947548477689458764152,51628377713585842489948644659072266207869151311965602916346234,6302292201365459288323809162464600455448544631620925073787,51628377788416918752234507759505395770365554802551087114398076,6302376021042255711665672284895022255878197050316531116413,51628377797396384811995575288948835382574397675317136658442622,6302292201365459288323809162345738863108560050578478901631,301051014280030657893312896,6302367041576195950598142841455410047035324284266987071873,6302292201365459288328462434312517766026662613974950816153,3464769504380857624012220745776635303680028484948929472301431067191807]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 42990938410534997565371956529083738269493166359612797143950445670072435547985972527379063654736966823380532504890973034264429064151672875739903897766782472607207955164970983809948627991737455258286772830644198992557698019567307989257475325492657490806247937850308712111960402086914772133143458521640661349501597426527254406922220567250393882955691256354625503422963684763775086475384058269578763427048470998735824311666080204576307753898479652698239804177542151551135903097675635474083591267059135678370483320307391082479220560636639577520167199646016259613407023530271347749787628203372365532822371327184274203814030365944745970267300166824548089510136996731777135985246066497731063152621380702749799601942212868368914237284551694623986884073350464897737747425013138259177290896399735154698448700879239243978531149523777298517968075606522843516561882679584156731484613587598684344747956774042946497977789456284626457802391027062182378102964349171360453506636095421398557347168142553499463001639769265398698565942717150008416626160697352985756486468119762160798237757708688897474520663991550907610226331913820247425584528064985075928009882067230641612902032451131905771975057267685294617212904130499220744543514400805421447079771913957073896427500164759636394429517768705206298536347290017017834532924150268453204197519634747251741715934902052045853096860998606549227138946997704209319022136125627988188359722128208663464597447600125242920562592140931963680533059791046063926662598562786238920203346884292738923305563800171327145604391638209056850670645691228101897038741615392839025009207640188104512879219678366112777054317506109520586383254490777776274771322550499745309492519297571328308059456670713052279215530203308314533878066753211179401588296698669594771633636530911922497250146441882529593002814690001980405205415524959752962508039881928066354978429193305358787486445841260212815152391000758955069233393939830922281849146861620423068510656506223654377588776943544188236144879302656102295249145031672193193668917990465002998920387030973941250975394801560610920220738535811637192972172732348503527509960792812979462102674319801551453039154776166308406262763886444491420722061903328876419828445197239874391165673497690536188630375308201514649367933420834155832758846237774542826652522337213881488577407393295899694553581609911256435321339482873547344521171335346457292115102204305472189907003353168184260974829975153190939140714999090862209682555766356369621782169505697006225602839512760805481486448450324148615404370551785632304005834086212445588511530420522799837256210572367589373256509351099943083472483845563404286477857447344726982116893410920954820928933753864635916411684758527821746683929524356484619559212604168003972393710300763393929877551800389016582831133599143200770500685805529009361719240767792071228050542792278089778700224826896414759796133730272625266071300905074688003709)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [769322778486994542031714985637907576063056646799043076,6302292207942484287043296328630050044263107715038300252678,4090296557361977900505666103816,10385831793732907764429124641892874,769333375756544063153668062260934494289961193703909900,769331914254906732250749858576101778006941537771366925,310731128745075742011337231,51628377713585842489948644659072266207864428945487133465291281,6302292201365459288323809162484407496077777259761426147859,6302292201365459288323809162345738863108560050578479032852,51628377713585842489948644657936292806480613995526187652065814,5149772753096001896003077540917797244419440737803419882041716793322008,28383000809649465393015889603870821560887797298904089160969870935089130009,628634369274414293945688209056651910452597608646718137129514183195,38874100146902976914088528401305622809108499931564761640684263763035990557,5567651926436836812820416274766600854110845182510457147917976778746398,34236126601859718048932372461855423584129391451661645022424234850666523167,3486193907448908450642180614689,373638795930587686261758772206698448526159381861887871014784928976060619336232,51628990819569300898888476961826924391576444359881517295905322,6302292201365459288323809162454696935134261589421732047714,279812635436746522958620214541314304868,6302364048420842696908966360308872644087700028917139024743,127826886267809202198645889599034479958140614939802266880602844421886935116029921513089969,51628377713585842489948644661181636806643464709720713215257565,57273321406136793738744811745239758954558673656499059667255242464391248313330165302341291149406352763751895051263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1223790412333753850877593735356600259031928703788210213996088856691375922707073028520523115579549937425106937434954949882737364745401172290500313556702760212671036632408974153576780889440580981283489793548856943050958968306130455898803044128071635394912964217173388730165836747314203750863003505008235459911817955026306771624082903885706378725403046294728719713643101269641785256603912456995361173879320743390040157319033902354465179760798281285246941445282811635824560724433047212541712828153621112551037722708976265959757723003587442823560209755914288361316129693476288510529518713470832550431381672347154278314641112883061048199312731312463005220249848052069939970486352827594486761558317350056483858356144328643217133224137613916155949336052170457468125145220442086934497848243453114352410642183280369727205537346555059391638617332657981074873375090201372656869316402204664517028116310628174934695283045988743254189680349140694802063526890359364100942377271606633755370898419835211375257969673936214093554122551072306141634861964028948366457273699072313507647160381529191274700356534455922829384935537763155971809524623452778461127774375720310762649962016305271222203183355531398663212954679666550789302607700445908858451645202801742829394802642053027904020627043892756576767239508287056732895562240846223045714188404874400631384254971664541281374216342919054172246331587656187736406804440089291412799954280121801906609646180018537428501639395177917638572736099435557760772167124103687005644124003186918582903596223077463833463555295798716094624188329533105330152374760643652894056079064669786247116713224963376830414359200267313487166407844895206898598621304669853197862846733757263784625835177854013436582150371778611049267796746385292748267090755404835995783807002477758180689693362022957892162436611255019549145828376160230757041289270094161924117178423053967216311421180581059088595646575769509350595481317641028582716710585313527476561011775259490145050976606240596851067538788930140765651011056271330475850240717003104572892026291622447398125380019428155843197552109336225147223875147454427449126953821014426246193185997528087741746807578026326431462837245588383624741909669300634997787633094176419238155416401382083998853800748105351812612166701006204848524337707525744050985894288695163038213705328654063835207989433315631496904381282217793780911379296574504511634230150209092694019055906972254244653254659811587178826178548625318043832405116661660556926651935011700089683804340464324069858240167238029485231726391564843282696284609906857659192349345289398728117913964724846363392923579964118177152116095114433599128483303223514403086281845524740684961831866640432492834531867614019739360373816727336172932858222640892724445042252515378970233380330532316815203480873283507864173790329801048572757139081694712180303511206839427798985379176511526853783838041700)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93911471983275700931605833207752389656134844591503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 400 s14 11264 (Replay.Compact.unpack 400 11264 193646057028744906697359235199181050636590482998049608352976714957385600936092490065037410558469067811811931252251976409437865730771108459197067493888017966751105900098556652084366561187524970039088600128932238490542413235602425821228770158288727307921916425632403623249524598866760803150777096784905318081203657869807252550662020783470063201086997913891117948670069075822891084148592450853777430352839771909396436572307882060952481501035096686481113271974942417401576476320195071162162826516064630217714574563878762279518335906535921506689959545364985392079864282069980742444666469161811446462009505921903570861528890606352581936840615225217844023250385847029086598661292484595628318363597124871367295717301122547281667960244568176669606669002264768232508601266701261889667461685581652907899841626150186940308759558909660961488284874516042521511012130355510372283930905631991203490826625221835894647120146061086422738439490614050622425521343666198959878882601663831316093070786171304771134069092738664327673868874082285713351524704983559866765895653993085260007293198215642485591689300201177730634644105046873058363788410128751563499795316428867566974961137590304041109426480616102831390582913637165646787617579836932000915558922076524500528223789600221745329793381774863938508858254829928520385359779375022965108516993121129583099334039248927839934776050376086963572474501222800868472344218799388628095294245003986527968090010493689198671695704125959604846546371590275095105761981230912872868282705289776195209060435197549338533203268757318197958644979095829038395032254850939032899906230998919739353249987229880419085623384034967995328891682340989697669914581125198849113705990831379561135029676154505031114646249024040064377204650520603419346124899823941503764393319934817526924875344277138734881215880550941888579216087555101383997225086077312415153382954732847131415672104995535761924027939318374276555351753833486702335342406710715947855127500994160682789374717919302891825687591562447769679154607442606099543407776765876012395737019919566145334257274476137468794890962130937483237429456453099596628970964869)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337527055233050609716215012252924309268254729903636061660119040 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11663
  rw [show get s15 11663 = 231584178501592337527055233050609716215012252924309268254729903636061660119040 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have bit11 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337527055233050609716215012252924309268254729903636061660119040 : Nat).testBit i → i=45 ∨ i=53 ∨ i=58 ∨ i=97 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337527055233050609716215012252924309268254729903636061660119040 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337527055233050609716215012252924309268254729903636061660119040 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337527055233050609716215012252924309268254729903636061660119040 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=58 ∨ i.val=97 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
