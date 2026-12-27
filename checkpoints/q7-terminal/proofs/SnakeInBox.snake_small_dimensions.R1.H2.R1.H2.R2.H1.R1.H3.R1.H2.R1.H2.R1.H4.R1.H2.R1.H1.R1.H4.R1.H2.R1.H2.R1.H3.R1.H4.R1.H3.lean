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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852274697) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (leaf 25840603766799))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 114910844690577) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171)))) (.fork (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957885309060) (leaf 1237015)))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 47830433718291)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019)))))) (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 119307817394327) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007063) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 50029859676187) (leaf 50029725442067))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 15944730714125) (leaf 51129237069837))) (.fork (.fork (leaf 51131384569883) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 52229017165839) (leaf 52228882882575)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357582479) (leaf 122606218076311))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 35736342749213)) (.fork (leaf 53328528793629) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 125905424130211))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 1368103) (leaf 56628540203047)) (.fork (leaf 88859811120682653817520134) (leaf 96218610196643))) (.fork (.fork (leaf 100616656707747) (leaf 127004935774371)) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005338427555) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 1384489)) (.fork (leaf 97318121824421) (leaf 101716168335525)))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128105521160359)) (.fork (leaf 128104984289445) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 102816082665643))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 59927477723179) (leaf 59926672416805))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61026184060943)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))) (.fork (.fork (.fork (leaf 105015240155307) (leaf 131404458762415)) (.fork (leaf 105015105904807) (leaf 131403384971431))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 35737416622125)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62126769446929) (leaf 97318524526761)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 97318390276241) (leaf 8855301943827497320592))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 66524279136309) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 101717107974313) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 105016045559979) (leaf 103916399648939)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 35738222010417)) (.fork (leaf 35738222010401) (.fork (leaf 70922862567481) (leaf 35738221944865)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70922862567473) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 48933166964805)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 1695823) (leaf 44535523139655)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 1728595))) (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203)))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 119311307530437) (leaf 121510330785989)))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 52232775721031)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843141784) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605909)))))) (.fork (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811278492) (leaf 1826911)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658223678075989245982)))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (leaf 53332690051161))))) (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800657) (leaf 53332555800609))) (.fork (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 130307497681093)))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 138004616011979) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 59930565189677)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 62129856929895)))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773485231) (leaf 140203773452463)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (leaf 62129722695761)))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))))) (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 65428660215863) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 66528440295513)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))) (.fork (.fork (leaf 141303956283609) (leaf 141303956283577)) (.fork (leaf 141303956185305) (leaf 141303956185273)))) (.fork (.fork (.fork (leaf 141303956054201) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 140204713140467)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 141304224719037) (.fork (leaf 141304224653533) (leaf 141304224653501)))))) (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002361) (leaf 141304359002353))))) (.fork (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3227913)))) (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3244301) (leaf 3211535))) (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3358995) (leaf 3178773))))) (.fork (.fork (.fork (.fork (leaf 3277077) (leaf 3211543)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3244315) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (.fork (leaf 3490079) (leaf 3522847)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3506479) (leaf 3375413)))) (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (leaf 3342661)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3424599) (leaf 3490139)) (.fork (leaf 3244383) (leaf 3375457)))) (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3408231) (leaf 3457387)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 1695751)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10469212171))) (.fork (.fork (leaf 10470121500) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695755) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 85771570872336) (.fork (leaf 86871082516496) (leaf 105562780467216)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 136349106503696)) (.fork (leaf 139647641436176) (leaf 85772107743256))) (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 105563317338136) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 95667980976156))))) (.fork (.fork (.fork (.fork (leaf 105563585773596) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 125354795368476) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 139648446742556)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 105563719991326)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 136350046027806) (.fork (leaf 139648580960286) (leaf 105564793733166)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 125356003328046))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 12885549120)))) (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 125357211287616) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15301640271)))))) (.fork (.fork (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 24, 20] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 23] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 15] (by decide)),⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 29] (by decide)),⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 44 4 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 50 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 31 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,151735020720142,46182978195471,81367350284304,81369497767953,362875617185810,433244361363475,362876690927636,362878838411285,433247582588950,433251877556247,50583172648986,59379265671195,59379802542108,332092513292317,340888606314526,464033908625439,340889143185440,464034445496353,464035519238178,85771840229411,94568470122532,376077273894949,376077810765862,499223113076775,499224186818600,19596021801,23354118186,27649085483,62015180845,53959954478,62015639599,57718050864,62013018161,195732667797555,230917039886388,160547220000821,230921334984758,230917037920311,477242008440888,477244156055611,512430675628092,477242006474813,512426378563646,24430153791,398961164933269543421546561,55572860994,58794086467,63089053764,55033827397,58794152006,63089119303,63089512520,63086891081,34536232497912903700555,169343313154124,239718501879885,204529832726606,486039175204943,521223547293776,21745864786,25503961172,29798928470,21206896728,56109797466,59867893852,64162861150,55570829408,32174977212080062009441,208931102888034,195736424386659,208930563919972,477245766996069,490440443531366,543217001664615,477245765029992,490439906529385,472846644777066,490439904563307,543216462696556,208932176760941,204533591281774,208931637792879,490441517404272,486042931925105,490440980271218,490440978436211,481642737930356,34536448719079703908469,244119770468470,230925091967095,543221297156218,512434432610427,525628574109820,508035312357501,543222907768958,525628572143743,244120844341376,239722258862209,244120305373314,525630184984707,521231601340548,552018464051333,521231599505542,525629647851655,525629646016648,516831405510793,31947657354,33021399179,31410196620,31408623757,33021464718,31947067535,31946543248,31945494673,33020809362,33020285075,33019236500,26576785557,22281818262,66311590039,67385331864,65774129305,65773605018,65772556443,67385397404,66311000221,66310475934,66309427359,67384742048,67384217761,67383169186,60941766819,60940718244,56645750949,302267762492004626020765862,274910391472295,266113224183976,266113223659689,266113222611114,274909317206187,274909316681900,274909315633325,257312835670190,257312834621615,257308539654320,556419732115633,547622564827314,547622564303027,556418657849524,556418657325237,556418656276662,538822176313527,279308438048952,266113761120441,266113760596154,266113759547579,279307900653756,279307900129469,261711418069182,560817778692287,547623101763776,547623101239489,547623100190914,560817241297091,560817240772804,560817239724229,543220758712518,543216463745223,279309511921864,274910928015561,274910927491274,279308974526667,279308974002380,560818852565197,556420268658894,556420268134607,556420267086032,560818314645713,560818313597138,552017925607635,552013630640340,25962752060549764190503218990452950,18986355933254229854498149997875417,3723878398533908715133967536347,295012731564574974149791965,295005647204103767823323360,3367337155829698736959615799521,1851340786573205404646491160354512563736802,30506011840789485172599468301488355,311907879299243541086212325,23909610725211147210982,2416152808,4026765546,6174249195,10469216492,36780085486,38390698224,40538181874,44833149172,3490025718,4026896632,7248122106,11543089404,38390829310,41612054784,45907022082,120960507810051,116561923903748,116561923379461,402469848453382,411265941475591,411266478346504,402469311058185,402469310533898,411265404080395,411265403556108,391704363136410020340699405,391706724319651455163306254,31289353326164871090447,33650536567599693697296,394124871286943072905269521,33945864629959086248210,200133935993107,472847183614228,481643276636437,468448598135062,472846644646167,481642737668376,226526510551321,235322603573530,508035851194651,516831944216860,503637265715485,516832481087774,508035312226591,516831405248800,25962752060549764190503219527389474,25962752079892577304348280902127908,25962752079897299832976133247766822,101210296616,37635807919851809476906,2079965361398734984301899256108,19797899952565706490440786109403439,111947714864,86177911090,110876397875,139587144321126226558567657786004550357399794487605,20203726429766389912307142815322430,295012141304800008190693695,114094936384,29856974723800339790458176694391105,461828554846805744978694467,3783299521305050677263940030788,461828554846755158853521733,473913975381508598435877190,494455678061052546466845000,24339961177119318538449310005236043,2416735834053376898483818205516,3723878398829110705291095970125,22068380863841420033864592079065429,295012731600610359648588119,117296390357397353511685126152612004619517305622872,2139382855178826834701491671385,2476177510334592010144664064346,113021456731,82956423516,116241895773,102822875486,696982703006230876627884922821027457634658,116243075427,301056917940763964056211813,24989077512599129068293972283920742,2416744296976998214624686018920,3793203039553154290014651683177,85080409585215455019622469322819801456,291385511383846930658562418,36750364204313750999412,461828554846805749273661814,295010370147117758516138360,85080409585223917500413821525277938041,278084965896596592349352315,3060342529211794655077981491580,102823137662,102286266752,113023684993,110874038658,297423793991242605182685572,28042366043830084112774,229723062631056051436032391,102284431754,30551231273664879989134,2466273990020326953745671557519,110337495440,478750269027835068952154513,484784271504135513069195667,102285480341,3819501137640591767,3070237586602510439716137669016,696981373615926277934134157719443315626394,301050571450086497807700380,308304126367774272855937437,2525627403204806843238224007582,113022505375,3783299521305122794240196153760,105505984934,8600633083084023788327799076557224,470277161668759962972721577,67797605706495997883648211980384342445,301058836672367999631790510,301055294375075096216506801,17039446328262478590200378983655940997654909362,302266286590364541470970292,102283776437,27009186215327559356854,105505788343,3723877189608053071708579172793,461828407236833154376339900,10304702164991478401066422056653249,111948763586,301056475002715806500065733,10304702166201142054406405964435913,102286004683,111950074316,4129922732009881355041239863757,102284038606,284130628156466261864092111,3525797111177821447951515521488,37634727005355653272017,193449531919818659144962514,114095002067,295012731672674566863458772,1881880445346907620353327534549,101211345366,3179184781248341435960600039896,302259054529800367040696795,297430878405763610013012444,3050428136091370625695795515869,2357267557714277038278685790688,24339961177118580650671964993720801,2436495720376259463441191571938,2466273982050450724810612576739,36749283289814641971686,302259202175839138057359848,308303240906033336071000553,1822452069906183584195434549738,696981374102783336584288512231770889916908,3763492480381408740881655828973,302266581756288516842918382,37487513221969311994351,3525793483219698919142050632176,25962752060549764298607202233389554,29856974740725743986936139547644403,696982703330798953933988280747377105998328,2060145021258005580073207796217,3723878398533908730519077163515,28558900509164714133691707377095164,5397395638355251557166957296275062692178432509,2357267558304590876233798455806,3179170265135377921183987667455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 55145481224387213702527242669198235070546105393300017209334288333352041989380340986638738283515509115302317138185727003622177738834382320382080781122025702212312506886148532851705497711969993563307418558372028815834833699649726341418012319682635427881960265835509547595491149055772396610464834491435816568811342324156790397233309798921539881064968985561710924527911769920847243806188075184105093566414289508023595804775245257144563770568340690828845977431157317604779098599777620893760827988986616838870396310638110567196473743692292974135909748206917183400815389102543458918482811869616905309587569378214922824709120479231026586241023687244958932171174287173511029147056849275985317766052448267961614275569056276961371664609733678196592884972078173162676600209948151599300485277692252766810438877299544310876441743358700703969896055629263666280742581629678603431440425295139429071523041565896548149529093951754272309315797860542736980215206272348862533899939574088425037840188976945907118195741084249038811775389898396888264228056757021502536893303319338716419093231866971941529751822730640744978558773195853824040318350957430709963123984468703666046658199322904154894192000822026104730166131171248913189195391607894487882518137535836736696463502708271019898186532210984895373312624742109841978019649488871946327874501067982787272127109120606016429696597645726185551630041527299353228338800275041097593392414030600334277893647704592012786573319347835619347978182434551773238308346417568810407469408981133110739744908820567789248356658667449312410432093566317637810787726014597056937300443566069460155481154095622937429323028669095268086087505966784756430350688044310957530832705964428065302663423018209957333417225729568718307372619853850915325089485434805715716940364866282986377628082675309988920885866589662041197517915809897573225069500651607960427186746452627182026905805345277843389768737129100615035230957475246209724203058285346041012263543835112601148773391508845207459859939561362450178090691778296572068318661272007550995491608942319579324398170403822128846111793404948351963709093091522701743527734578076538451982163676852565725086962561352997219545803191321469138434156471929580307246399625439230733834931416726041560521231345599121108615700289388252223691523295094121184570283301292789709245594038805049364142074385503203641201312175043674773702674855100263122787383123809980355191338756921548461603544406226459726157951593051326529081688659716180099367138077991528211697576762605250006890546958870430638611170357559615801382685262573237966132532397143610084832597637118010566108226446490770248276074653473353474669391911801332271157829088317813516545570109597016510554094909533491482064301428600319398742495024908363453006109512423772042412798414749790288772465132854032441813520187125738115596200013194407276773474950616105288910773905769701145086123931768905092802782160788122225763393551250918842051826345162304743788107256403128481905518641004168477249311597033927399845656797345797132787551550110484528774255456429025428661354412425335445780464653998550417548629660350314163095850037926195594341135205487301305366376391837391030435667195473370951603777144832661954544007827554701899751720403984053234179820606232672977793521801276134264743252710436379779901802548028488830752840067839928434186977458357309802285213737868691496093286667127767638141543036824688222957566537622248551045221013622275787005065096769669341837931364319093737101883288960123121426301566856786066150023974193054130885046704071390014528197131747903943148172681915814098887778191896172010235858609216154013820532942140608085796277803865051848222666637686609927319704430788319991698925747100057355988775415936444203371796802840696883241217956094531776968193140718941072749055115892045935935255880053393639796432938429091935307918624185876183716072809979619503877219754629414103420566264360629668697846504231819597066432844889634554108674516121694072524025885371309299051317594146409196691280998113921367063298542094185500545235366637385758425215466150574625141085655127939455246131849891894239026331795572382567042996960259200666351692646056024322469281351315653610842826849097808869801467511357194599480391160051797727835755519987554503304733853025050149559981352897029544727658498910628683638508633557636735287079929859713995794101318179777630752353849724245114882)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [16877015031739133515244394089550336,308312391481982579375968769,2050233036544253600620505764360,301058836456188620449813002,2357267557714295065874019062284,20203330220038257443828897170887186,4594126867935236630,24989077542822864908519858592584215,70456386216624323759461067773664432667,30551177281039104840221,23041728506159402222755218484400672,111946928673,86177124898,372358007887384040822149668,43204940494870398008804077117526118950,115170382382,94768239151,2773248033166826051060619678256,297423351269384840449135157,461828554846790351815905847,3367340786149004507199608328775,3050356800613450082208637424201,37635916008439206875877,27168064288131141714046456613414649171900025881113657362088516663741387528,3783298311641415349487571768074,23041411585044945912668983036089099,1546380662719439335259263543120619130131214,6302379014198233413446986202882547118192482345582037734248,30992789678531565876414272769594217,30830520495764186554687255288386411,1938453072505124126963317885601132298507117,30506011840789780536677421177148271,479948568225676996370371441,301058541254246842370397044,2050258427971232355771149751185,3733781910583041524623105069971,16994294982106795638647834328158041470479111062,297423793991242607867564969,2050258428561528295862832075693,101210690478,696982703249649478249851455884525466817456,250275244286140389312664497,479958604479581744309408691,70457359891139638563532955323616924598,76740511726170566685478748403331434632718422845995726985466818,250275687007998150288774083,110873777092,3179163011875464010202855445446,51628377755491844624871745020748089683101786252540118503429107,232516303749099221965402793576811118474063562734676958048546662680195437958143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 528494085606723980654104769913882411030026053626554928946734926679854171649818287091880720427716949032986634351249759783108809619621620059773124963634571065155004909236356743573580385825536771365042705560429251459001447350176398777412948496964479287780016309361187349626297141128904664825589278301414852310555935150301043726515144717319617913883976092709958044971419024216878465215739655391464690099858580145751212522742918793092685703615237768386177822467089159159179039213036295550622116975730952144590235572435470310640019426776722081191470254671439356868963489454503400743675550082536115791074505838864474519552543963633188073024467154825693752337235233713451830006778012249839252739543085141821942518290840590629710025437953323197311724944747245228478967933681142271503755873767757300967976313494074742577168959242724638287357860368523724728732480357783456073279430657254621095924871859967170326380026506121974954490068671712994503633554909597289174649618894457889992700493643362705954743070324478987105562363345885731896343250586021302469995609042798243680697514635785892220744764752784638074759735812246762497847495391160459641127546278190404929065953686945061356630720995468785580438875002171445150029467325201411826367613619545548056790739282330300462081785955292564722425923343857735925158210346117204083140539520320839313652755051343509791546353433430692568971475073830256043468735352034886014947970686339498659494979287397966157844714311466632728594877858494847161377602954729806372425038008346773761013905142059609794702598284845021107998143423869470650318388213251758378551306785784628728661320327828896223238076512549704172768167390442219643940441318750095201914466888582088488627259332280834922721724595692926049924997732512047152231985626446604318948891084802482006079330177208486472149399628884712710588031960096775983631727068829607801760110527592501568155257824650818059432817727429239859913715748674005669422215823237985484790854430386835115142741851139620333164645812727112853135749981568457386197229465802132071184472169569507860268157662553172714449874657728028334135239813484270264047419466277675171793884622205499784679548768939287589193505199939502198843565472130535198335103119631906685114955894842901540724024483339567284349979100189610860953576946763875192224718750960364881497203540991578968870329553887471824387660800370040850868591110181470909110295712113156713646138450318627037370581439910028009723315457805951617240017573433148826033492329234439734081069448411317606675283751504300169983504350571322728620410210967138249771979668623554224638073113739880593269106447416781820670616749113968765263624968413018463224080711546602066129886103589378411670606466300244589526528691970216235864273591540340582648165169505115842596848463288203292649287829408096875745709211326293862511673588028533612800355856437342607926838875871317600384222748761081855598466379886267293666710110815022497358313479129479906675051909876120264482357566)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696975387951878086046353748768250269406223,3060266366442401038075685770256,631607277945756658586032111525664624612369,6302292206480938059113691763823960440634535782514798531652,16795033614405725789922482620339272,115168023625,3060294170850303987673679402059,3733781910583005487027845076044,116242682957,3773381483992360453135567295566,1938453072505124126963317885607733932201039,30830530399284500837764636974945361,308312981777792938081490002,302259497341767518455141461,301058836672297609680688214,24502240263406274219370601326875735,3783299521304960605267365434457,305895130246575282252059739,101209511004,114097165405,115168154718,37635771961429442106464,2047375332365407694500056957029573159162977,4129908222390964493305439720547,691534197451419366315262964140858274223206,3723877189608053071699988223092,27585315141253940271372237661836406,101209379959,3723878398533908688737902826619,459410555597551108461859966,3763492480676610742045980365951,102283252864,3773352469772257303688145933441,2436495720376259463445486867586,115169989763,28558900509164714133691707108660356,3060318349957280364977865233545,301050571432061101766022318,25962752060549764298616000473765060,102821303527,696982703330828645146361929322973008729323,93912720993800165649600031511231573641172383864052,3763492480381408725488492254454,2466271570988042082564615312631,25962752089563983969367094224262393,250275687008242279992562939,30506011840789780536712618435155196,25962752096817538850997489246409982,111947453695,3179160593728676871368181159169,162184964378319173067663356096038966530,3763492480381408776077034001667,658865759700681747681603477692520106956050,80427948944520380696730340090217370899,114094019860,113020540181,3179136414621700494063458063639,5068892916510053498324096603390278375298545711948543820600565270615322,110873253147,3179143669062061910572315120925,769334106507438955178712110910895407828108842771060004,305885979634683029876970789,2268127411667032521142139196710,461828554846790343225611559,249922448552422044946299815446302037295,769322779111442632839599183541028557413957756647806275,372366714822651027402134852,769322779111442632839599173621785861507658879155475837,24340010715273661904777133165548927,116241765771,30506011840787714231125196656088464,30550402358412214441393,5397335743342004957008384139956039195459458482,769322779111442632839599292479752014527421947770738121,769322779111442632839599173621785861507645685015942646,36749283289818937464313,250275244286382310325523963,5149856689092742722996061621242446897316085794825893985469568319100415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18861919762739500798231699067880142369886063401340851113817134184510276659954901628989389248606903395243784046912201634720187510028710044210421743216147887612977578314246867143929470490784360850030668002488729537036254200051243379142054535639023160907903863975975768776859153251293458692906054522312812610358096750141771973376114251060195534814033276719442104397555715575379862163847369403742807271317744863454713933433913117009224558660931129328441384912114543900167690491124994258316808974709184191706989941687100316673655741443181774218335379335322222543441137033402195062259891784948211248604229092966525884779336600377509679334550807775423061008854750488359600564645478238438257054865374821159150079155076316799821381135357314664472874999596662588980086287354053541712709943063620173087880365624222235363931580427955698111965595052099311841560404281771078470818916444203292353186525591541592453647925268003498506838319627776138313173895093578858759293037932768940661590301835475656446805246807232501984258392265240329752641694150120120405561273800871655125429413071240873019099066565585929915508489439267483942090203151185145366118682466320199253632424540370623881340189224503458604449262841500298437602321945563540656524992071758338986768642824953118611801297856754454937041147595281846112115348910126846219197122176783697611226851960024872217526324578415942031080521903349660802385459207252460508425101819569848166923445179763538646201443132849328869978639031941892239009531091248864932455827449812749989462799133747320808670927790313818981593940523049954882652094848704862898198580512987937304258302607977914290257357673527187138388040279715239101781561642311360551731189824136408093609055499217878268011702599410182497514288333740739537091481075321328795021932557826386895201765460340972445023580880012950557919137549513552240581211744765120728955954476836233807012156891558799963673891036186023819137891923270819128990575596723888744797629474919265038858154210841507769844771760763528172983813904866441159976346169776703392238380430874223375903444648147716424836362496975558045389114062079093614690109989368149043881199416816353069179068586531009022879758375859436443301366278551229276737118927824361659151479931563594393018580681361729436276381202536280269084721005973733652607517946244356278294159862569751512255974680487271495073576933016851945128401415515874441207193940894310382064175530499660887005197984416604682531557989933108257993349151012929342752807261275944107050390342349718895692929923206900665124081191326156843930947902219969103388644439446145692226359431995284810322430364556020381971179185448239613992784951902895682077228638431736408843286302760773459869025752096603334011684021749422885389146214831310387321324489851452360222795588559478857713111453778709436787827604901235343240143276854211111688695148232671914197544658373582690825850687995935027374953040123898299358592905423082635647838241325747568871877519418443517318566754265262127704588339203817142744653686985652722998205430250714449779677157385013361444743659876769921611432916259077240140172484223514147176466969423197375388943150202620610376)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85080896313544063617944993504364599011,67797605706496000835523644320311875390,93911472059502274516552633498753156922318955910990,34831632655246777522000,232515751825123716239034859844292380576410986445228559160200150646866813818708,3050424501049698372594478258006,111949289303,2416744296976998214634350712664,3733767407458171298338078070617,285340734711801393967175515,696981374102783355927101626065837685217117,189424401348636873194902144500269455203,680645824944624516937202231289189549873004,301057360662648111433389933,3733733552221550857218802980719,84415795448678549124482310457865508721,3723878399124258614864468776820,32470161148251430590326,696973397761173752458366480077895551162233,454574999821002989960435579,29856974723800339718409370964760444,37192743583977506772864,3783299521304906568672933287809,26043881735241000870702729293338504,85080896283817780883480220993607145353,696981374102783361978372380764608531011467,116241962892,114096773014,2436495720376259463439580764055,23909826915584906827673,28337117550869238257563,302267467254038449236809629,29856974733472189105270564448540574,33649779844097590302624,85080409535713575534448343484636207009,36601258895891119216547,20284846164662158320711406885869478,23909718829193849739176,166172485690399667443894345174160054187,34684040540910610683821,32321614270791040505775,232139437269527187454072752,256314707179050564649097137,2436525943521749829172438079410,696970071039894946381681397786508253992883,25962752079892577412450068075026356,2436488466673677744489534003125,37191554706249824999351,102822352825,3793203037191682791817545258938,3773395996563116707419159271355,301058836672403184003356604,32026394321216353146814,37486702611429177890752,301050571432061103376734145,470287197922664710911760323,459410703171527897864083397,1904778086312758943805829877180549509993413840955670950477441161771102893889722313,422944692818431650386781478225811008556563275468086948375381317578,51628623005671524557481648337889792874638135218478241329616843,51629113404246428964977890608198698412752661992115012642445260,51629113404246429143383852196443683545038408173301904690288589,422945697399953502337621731371671396827225968282732447428190312398,422945697399953502337353948201393771231886615478127981425335900111,422942885233841153212249622257213297826555407230584739177763870672,51628990873446097569692540166374999704072737021272845043800017,51629137993018020695022942567689606133754364420228574669608914,51628524925955447460551420912516866437731330859157514893039571,51628377803391831108025525796496765120900682019306444749707220,422943085953962145693443995253866130314872741846864074685866743765,422944692892006404683719537215958471477475264049857857478702045142,51629113404246429143503634912994500562708208999770403445839831,422940876193436009812777322508302097459505950258924951407903021016,51628794672112692414787887386076920903856078717244429837965275,422944692818431650387718136749398240338841879807996521743755155421,3763492480381408751883483224031,85080409446555291025279223808734009312,32173968282603196323809,34535439789602838222818,31583672463447323908067,36750039967126250624996,340930363831959589640280037,442485446296811935570008038,336094070185619924984600551,336094070185633119124133864,319167042423459685991585769,324003335781555780356020202,423142632894712303955417067,3464762926983458044621898055662232734211040251064093374021454498535405,285340291935918021595535342,253902021312832249476519919,454574999821002981101967344,308303240906033340366493681,279289906697023172663089138,1257898213499540007081870235635,1257898213499503969488221247476,3723878398533908715125376587765,3763492480381408787059264886774,3763491271455481050856539723767,493256788495342665231177720,493257378863210619048630265,4120007120223468589941995542522,4090253029095270880087980480508,4209143638755366494641562392574,115168221183]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 29412582583309897415907792320551153184813488970434240764169095070545792159013688437706471565678561167364217818031529927146538163389188502198567479018512367508892285907876508776723682234085883456940527616206276969922584792597880938045041024424154412831348313962156208018806440605297754087334596641324145797745634397363886327354923561977154929462112240940028760187190571229983361583666445698494810397128612430264076934281668171570030421566805632666410030103957452362663703152639078680610504869450215404420019776147077516916274687038708888025716995839971739305920977032068596804118374104230536952471448464075639910228771945222727074566984216820257253392299849294239368250560965868078580029151220128914904763020597030197830274232374174941760896992014866152898386416730179949730002960891719032024876809996445955882629135842457902417316758762289485495974487646765571528324621491866200790583513208578038506614646198183700203368282617772590910369100299101823454445152844321695282015339140537393335989647466849735471959709280704550675942562404854679572876877834294388651482892481658672443680499890047733969213892204838870427220691058343268986682631460963768669454426248127218439664330381027751408449355871443093983548267254941659332157102611660387433000064618367927396341919830160270049026125009129774950086593412245095238952740229961865945679144154607267539204842852978856999210339666508230521500524757069296628993848616319385661920573051939603003807866539367288239406315981010669944218895882718578959828370263862568617940458010154220602118905777632600426585019826983842252305330607330656588614235006680416114215181146539039048461928660996767338953679859199483251350598989252970703145593078133995598397997987336345779924378005216467589611391709801293298140613250371744698537076350031778280592292349372850309708192136304316677137195245671059249869080389720576354845465772779896049731945809827333008495479754392629922612692130463196202048657713714785946160156035320954043949982183094823466230347591867946330247306424765741234577036240171304909492778124697912965742220798044959035128406454490793152319209629594731351479847331574544195847714580000547490244296745912292595397181677336412885945216249599492897136129035386897176353373811666789998654091973456674006862736941205423364444992509073442546895233526780793000120228919758739516868641431350694708770136111173253283858321341325621783710202601486021056805426228379475281795823869810686526485188621759364265371115299999348239012507242476968270064291448139895460874315286255317446312254220980192833909288258403297029947087169932065294400142708505811614587363562257085392619595806293679986802128095335344158431684305900274408714557238488681050754720740797722127314807512042202990499406411152517394013322714132309139359972611711453724935661816754223724130151586195127805270383396090309107493660267509960539903510795574538355548443039256399084997362645242460988398310207931481454725635074247475737998004257375911908436540796735054927314627438973585722870644618374815396101938305412432671713831992715437404373993474739689322056670470961254388952912611274979918734980609465698615526742684192792758455798832769511889441212364749324943472)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4248757717651027156438692468737,113023031298,4169524719433412293938318612484,475112864947218479671547910,475123491568991181428037640,106577565705,484794307758040261008234507,109799249932,109798791181,109798987790,51628623005671524557481648337889792874640643975672265828636687,51628623005671524557481648337889792874639463384051548417333264,51628623005671524557481648337889792874637397348715292947552273,51628623005671524557481648337889792883103272286927259727992850,51628623005671524557481648337889792874634445581336364095739923,51628623005671524557481648337889812697397455770699433162217492,422945697252789027237031233329792341637461808006038403498491942935,422944492049255832994324576858223085765509915468349350865806989337,51628623005671524557481648337889792874634445581336364096296988,30255578934535570724893,34682797512225863112734,4863988760683452449,4863953572553267236,6302292201000083878995072171913201545746023872575038724135,6302292201000083878995072171893379998007622412626556262442,1198451700629332496592531134510,2505885652097600298778958633007,4169536812676645655879899420720,422939670205175293024072755057766118359363059246596914364009584692,291385954105665107338074166,51628524925955447460551420912516866451032761501875408695892026,422939670695588833339826508922796042200381488387905468546642516029,2476148492572930182314990344254,2416735833167861145145346496575,1904774467147267803964112144543202772771399679302439748816060102857673184655087683,2525695107773648276458404780100,34240472021809630517319,51628623005666408766505880163995543960952446291171093901645896,20447046011897116604632826269276234,308312981777792936201656395,232514647329971055716372793782232526993912444910155843142193862876826859739212,210375525601278711494121549,85080734133505068915752721102109677648,422943086052041860309039288150388585037624817263105949063458494546,249912064196397928856942538901195331669,167502525477800362327216208234809530456,302267467019816075650635868,2416739461273719753907621894239,27156778182317086840929,28383418777691502884927534131060437272683168550729853510240011685140535396,308312391481982578569746533,2436525944407211570107343935590,264782796933714012697237608,34978161647371867461737,2416739461273719729718365952106,28337333651061303842926,166173297343346817027320409715485775983,308312391481967185406957680,1904752753921680369064688599645393996593839113857304583852268403154395929190504562,277154422952952319775224271699651991670,250569863037254002317148130494045100151,37191446432920582396025,91546622079,85080409565402373451361176314947868808,279811905220486822755186768686405523594,277153449228916991009379161167478528140,31583672470044662274189,24989077562165678022353925388540047,279289906678997778231400593,51628377803392927234253523973685417884525219231571186699114642,28337567983399742740628,37191933081186291554454,3921925832277013384419533461656,32173968282603196487833,5174273840196140618334971227265175119138003098,61149356139072222536005628373580257437,277153449228916991009307096971806906529,34535493832798366832802,36306615475246240864420,58490900147502390790198005455852804261,305890702469599640033040550,3060328028448395935792596392104,307098446130145141824723113,26043881727984345999176293940336815,3050424501049698372588841572530,22717170333585195676965467746670771,2832520458062155433599218325685,26043881727981984815934859117729990,22392978635996709780170508754622664,4040787420632753455921579235530,1125473186273193690495435806302118689965776031868655822,2069121502376488532258625379062502541662418,51628598500710840167999260811732859514668785021615390944827604,2436553755900015493231129434325,51628377803391830126765511812203756367473722080372432542537944,51628377776446855190114320160741610080780289978671600451885273,4549820300882864026717566634855085872714488026,37045314008291889780956,2436495720228595432264582240477,232514868253286935398357715298372804475152228690867580540645013636203263989988,2297896001934901052658784934117,295012731672674566862412006,29856974723800044570495395249559783,5397335738024849505672120249802769003003910377,32911838036754411624682,295010370201160965587343595,75529227005228871135702049142757231277619619600500240580483309,232515751690299296517953490306327098257110422391419664557563245207275307440366,85080409585200949090504828480282990839,265995560126495510560413944,37487080986365644445946,3464759633764803591346029010228449122361201422444051543680295080728828,422939670205175293023849709492161875078296523840938723190481787138,194660524026999681231362307,36455018197933184129285,232514868293736730234502687084427540454569115152249616093099634225221922625799,6302361055265801680877818334626337622469044608264710822153,34831632655242214119691,2436495720228595419067758450956,277154422952952319775224271699652516113,19960020536583729518288184865167635,3464757987657644503542865635757283366849645103891063293989294737627415,422940876193427022673610936214169893435087694110151845908795791640,1372184672503439754331684607323863545420060,20447154954256206821151155791468831,19797899952564673418709661704132897,1372184672503469469728330842999769879419170,25962752060549764262578405214034212,28042438110221288937766,680641837260320210849177688211651086850345,5397395620408969733193057233077596967095441729,168822178809387606603971444087015479619,696981373615926269470915442552304879704391,10142403264407387126731452154550600,232514868293736730234502687092100647079795717263688379726872426378055845845321,295009779833293012843764042,3763492480381156550297638574411,37192905966481298561357,85080734113695610434880810926968805712,85080734133492979066594167933251492182,2416720116099134423836301367639,85080734113695610434880810926969330010,259947093583189105867266396,2436561009897618968197820127582,362693684952231313743911264,30992789678531565876414268742539617,29856974740725743986936139279145314,51628941815633147190846701701419120754349264200004414215723364,502932032605588156948683109,31288488311733822855527,2693894148418124077380078541162,2297896001934901068053290817899,301058541308287839143500141,1361292982525234388692270779564035243088240,691536856231969060364920366684918390987123,307098446706524521676904821,307090477604956506113710455,23024275005885666859385,2436487257009826217531498338683,4143813095423580540,461828407020607583086942589,273244834714925284021344638,3050424501049698372593137064320,3464762924171193771734924380760715335593341910263036788421582290065798,51628377803391830974221054605313026271686372383416275713825159,15603949493767832455890571841894520200170403898560776368447707333929118030398060140937,4050661917871631396599383660939,3050424501049698372587767830924,18243686561005654557808087485114705637470837137,1065681701128784267321395332142932783121537472054204824,388084079850297963568535961,85080734004727866412416634278225385883,422939670205175293023849709490167221580258656708989512929432705436,51628500406018754767455979425769070633974832748581734149134751,78202791772946489876602809969068941368105653368375881771083399279332992904909344530055180873561348519,3464721778320796000451376552343927436646109382115564687774448893172178,3423140386208717268,422945496385533495959774431996281538861447758278034429288732072406,232516082974132172197439834659187313470093738155502576521336389003862108183003,85080571794990405781694210867874372064,455773889440793453876877793,422944692891991436348344143427011665859778116281786426240194222562,31288920883831541242340,51629064445204680723778459661201874200809611659433104532478438,493260478438632557954406888,696982703330798934589699265315005591984617,3723877189608053051911195859435,696975391846130435672271264922239427549677,2227012519653604516969650643044061765900782,20284568800803837126079475362961905,85080409446566169586263853060223277556,24989127097901136677734560738089461,1904761801062277805879386157127644718129448053945416684027596523735513511010671097,374183153098463745821511475211967241250153042697918973,301058836456188616423283198,696978714916506173941607858353046203406847]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4443591851436319046510694674207074230454124748424157320348018783119171375070474009166218053855137877261893703542557163811765818349913052329003739981441533621416641361545136583630548287851420396506298814710511371085325359887258795634323314951839737544992343986829491305134695996984870202938191367890613298518431734808678919071142505835201140894950086063738973918601239915265455208420620905234583291308349152904381714951481970142340542744229201452443099914855855195106713672075909243248210558130426957132285044982445186677556054627742316269815109519956273134126203852914129061082649094184092857117686586505331473281958243098656057439592024597600466979736852886960754634269195054766432085722300238436719594825587551501022632852370022650469797219917225491964136991208547336260002032514564592945869664350189687983328774011628456586232297489650758978832501683474731081861143925675962685178976211893682534188061514994809400394347456173663205994341563282821104953464179449401737905801061688165771081635408795166662787390078409744781474765935459118161618632271869119078058313152006167797778280016466751977810305155542623984540317480993224113631899401806846563579774452506908277360217376070709431351321549811276351712680352863177496857220838552167117879957641070415556452363621726341141085068436469722753507531711178501541898614037484149767220184965705068589867410680887980339313924924207831819097946691064369786919755202564921449035983963701956360878743888095801646857501591728265089075276488135574607269164587347068138950561441683587818685842180832753372825302119703042491546962608308365019596016184604454047163567468389908167196736471281126349765200639242495519255774794194964677337880660188796709440701475770168945996055916965742666684994212354586929214360892793321299275122337093961554989038895538611195736359136358931579055806530867122315698121341381054308835463292466154090388855550329208729797470879024923522810101316176958611727017040031961945034179260425103516679022155250205689860646120273202802649024605597184156738109822530164271479927598127352696434712008678198653918579253711807542746295770162141917514182212306866789199192312755061865074571692744293287383366530788567075408279156695877807417666314088481122810147014024691768578928206136196448878577441790861531260510203801771227098571205536177929304368111437990247032996840936415149148945278161972738273096714725887206313928947333375246361029915505570290851140473629468046488149151686394788707703205295607647260829542446726181590244152676880441087737315463238801748745847991131266373810851221325868299946220996073845323470476442773338265038512436812833191520777119179166651344518397070684800160027386520831280690921483450235212150489313220152035253814806406537552286217187102234841788422202344066240905444919527951590290977193149449975886085533298607120569243033431112700777809546896426473437214244951100869370228233957910647776643054295880427772349381228224933956808044098850092504832216911367501210368279575413501866746000582759272074919986985422753765216275509172111963103677445466720242677337406021715455814131138546523710163643794692528121073120463784108982274688082287069932915386937557498333107530838210577395028716670101750695934256888804235705714569773192206527681803879185349714863026933704342706270345771696809269945801357356088839484668716009647863917947099971581938626282216407500244187469455598841911894503200794774029102801907298350581366329899294185095847434076562422105818038800513550972250834461305462127904054012888814117898244137898050027059881191909894924369387134240914271959004260496530694401870332234915848295548763071590041210)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [549939509884731427354822205739844720663043,3773352469772257303688146196996,696941492232277942986023552320022304397830,36749337333015270103559,81345354248,696981374102783336583550101968689448753673,51629113404246428964977890608198698410334662778933164616620554,28558900518836120726619945607928331,4080405121582948001592711846412,2456268905473147156973986945549,3763492480381156539303864474126,51628377710592687136700403990498928413138262222640973878270479,44214974365898902536844484252674918008472383724049,28383270479881873018809008878734894046170825719402605017900252439360969241,2416735833167915194939288623770,422945496140238416756755310195125600242501738274329235105531173681,44215465025844759823644332524198955799596689988413,308303093242002159461768000,297423351251352848142474057,422945496140238416756755310199114339261788760548341988114043902830,422945496410053414016671320086190518797971163747109206875754601396,7761508758292286894969619398900779978993834951,1904777179919918067504445825384612396710063899907178951309842793742651516150225885,575683578488022178945242224819742224490223354974983204472047837598329195636349286033683452898226125806591]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 176173229617918720076973323385643766679601108000548305734586796247047908888440641981780376755876500492985288852910864384373970723728975327967759971703342044522751999532535073476038349917551887321504662153464166934082699226601264149290372253129083994355452945387989841278688291201788371927266472267566528321015363729166095596848114953930248281582825471472892448889274823893449611379673824207003553027923330796859227415214351505032654567779800098299668814581093307594222796310175749113766106896106125638792965886776889077437163645310395707646336304168933019493755463845013183291483173798299528981732230763742800367455463658749637761361746968403232932412625643402837823909811677043354824697834147034995975141989872656171648145192952342262795951296833907133562151524523093403689662728719446144189166425950537940305279770549539998144317663211646089681129118090889049599482208728899037607629765711084942778250863352740584847517388272270318658298847599758963396772435737268276995421586125038304594153955204710816205503069411980598311165229671782146615279533809985099803403703051493304938065002577094789601960355912246131948818613746475855680446420579377500427778339721033777903677164419387258976468522275860397942482746951960072192578454405949230947741698412501536862867832679069299496072350610596144543128344601744093713154059154914798708202436307696528644811877257930521995501469123978405502739716217221258972506908577369029300283943719599376564828241432630388208160486701552712976645151980771629223998572923479992469772750168448813133688315467303433496413533861098134354821305895943206434330542068521999207724352762398507237433820348951204499841458977390104069451529704449982910827358228182034442364766203521037753638173026238132706090179703585789970714958954496969318884999467840907267163882523921385071499697876244758604067178685754498054542415473744104901528827572576028022042280704811943726216192077009443019123298702950477284656391732902389071903484401394281444299626319514767935074163532113903731672158439308175033326963545134146792791833225209153950614420819775823269238817910828591983773481271156533153730266324873595690039672191761730970544679985502664432902904910642360394729973646157774991969382473750473680942847694060345856198227177001905754130307161758005978774120484807839006525629853144962278317299454491083980663156183270373410390848688717735994823806244915289769726097952479736396076508957656197108879374230333285708013953868373556034422886952512098656861620186293516596753224262793194865752718830531979541950976788501863736051462278477066897046833341904309622477098017887305631605179149092377273510050587403962987095845115462367711813740443469386324705388525827250280001060513743920967220499399450232245121340582717479398763601652267153528075525040307804749123206499055245404016554301470266982019089602860833385377392548393186401979660)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [17039446328262478808116511819330506884757199907,4120019202840080170391631830065,3050406367162404153156858977332,28383337896205996949264693000671897027476366297654609200389121047608597558,51629088884306447358002357201553418006814743710242984680103037,3050387024349290319090063023230,6302379014197564374756147119330251219321105278336301407359,3050387024349290319090063154305,36306507388855183973507,25962742157029450015565003040398475,23041778062448813709110373809429644,166173459731331928607828339608989146257,1546370692859918862853756888927043240729746,297423794045288006176939156,10225109599637741990550980380364518357369782053277582630051,238184952586128548187151524,3464771155711644358245379426375568396607639638686335206701093377973414,479174071467806077403963278084087413873833,31584627239762734587050,34979170576848733150379,2476144861367676229619079421100,31288416254140858670253,212689137054669062898731228599512734894,37487243005995965783217,25680714304861597834422,3464771155711938582411755604198833329763737740835975891103661643930972,51628990831541923248561757254496396143431581915852069339045214,422944692671279151562517901246114024032694912342396654313528532322,2436525943521749829172438277475,3464762924773918233758113320166808255130502931932029612047824422608231,301057360662648111432375656,295010370201167567222087017,3723878398533872664338930376043,3050512758685062296699623054701,3367337155682124784364033809775,22717170344465970757331703403486577,21418937649326357709934685665238386,213351479115658648808232851994165288308,310731423748865750736870773,3464771152497572095330197863127356534509434588890380703840284687375735,297422908529501671079779704,2436545286334863663240038784384,27585225986602111447124855753579935,422945697007550820178377801032918203838211384310410814175007120809,1904778086202034388532548904507501772727203476479259668255971966891941427940859330,696978715159736605054662801764389818605004,38633489310333731006046845104539090052782773069330029705522476370523152483617391433795745429575973334619776261631]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 39280329716255948965204961419877553146512652467783250129828827585422815143885172253104765015685420194265820808103009528811723870064185127122124542456483720846329535620979546799373722411466158270841998980513603180805656198202695452497467967521011275328819664264483040354387060718933533270828062290781918111686364432569599664387098592874552792777041653703082880526722072795819752338501786845481008576556430904685885823472171800420532303788198078751428820410267556894124944873417439457654833345331813211258983989340342174575896623386474559776474737031563834386953288504457146030443555213312966559695537232914931014312249151985792883255232208629153345557849687157926402846080788115470100360763584625189008333387599681879423011499933078374461994805012943552201178789324753131503711912631216755393097138507937132871800667611132546438734916914731216249029054703907413502844362162359278915313596285545500005743244917402279094710461054281954495257804012855401294309345505278747803083899023947598900723215561610038814796401206080988503599970148935665268176503984100726509112104076868226324403311683865547163181467985145724312305283632713330956500425959717384046679993378922672629896039703289173317245256373392076473126473417841715947735005488211678877389020094375306098980394337358164707900055791622347284361501254720044088070076874167637645018835475284328022034389246074468155694259917603892898791696345649881535878518541610083371979965132453942544526890258133723745099238547711911502140825285462449677156183666223224135837764799974981991982343617113936962813856829202911342914030310312663991441442133076372518316673545215863828275810810800870646394062078294939041053008093011790472342982841398147753233447995096361517096824796972425917806064256295627845643320538024357625262393907285126229297227028718669357001264695685250302323878649379390095049731056245418129596531024900767253875342120698081522308887335914476378304529120418692289913723671913623387210683834869172357376951748106162099627811518486441240862289092216402618924666563836170778160789869296074517572971112103141552983473906653147527910140025176043778266231367581685195553758619784301197909502749869010830681835444153853626873728029726127334376974499281267652100777148387303949254154276982875745229231532144701115051236554033792667474685981507928886710668444628074929231884932254552404921882138795186610859927375017855986919706863943064861365149785307391233445752198905123250871076016441634256403789442530309357554966255385781551545540380567605252495131263995777903974783935224277576253507204411575461672529974480080577007444364150862668450883883216638732338050942954215761958052161195122229611615014435928388958517981961637859413080516018871285712560851976694111575292469946136771213780136979813800988958766867464462754524779667925744782777072064540470151083259356473619858842187444172422763044648364183443512117947649103787489719278015120053793985569303288750952428686135594402339240351795624659574018112212903552824803382120057841670022672516333453992)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [307094167260240339969449491,51629113404242043478805883915151058786902902912691229768982415,2525695103493445145635467239312,33832128924828120125821589575049105,3169263123504034417097611059091,33832327020619486815331351280918422,232516304018746415702067309314801637427994912885092459249244249509218487803799,422942885233841151018569891342904177368141968667699716173088595865,696981374021623979145520266242244528086943,36601078573765005844385,34481304692310739782947567937331106,36601799341020408356774,34481304688683962324103680413310887,10142324010852117916111627854061486,3783299521305122776650427080624,3763488852275532122114085494705,24339961177119318538453712347701170,93912721124471917616922817157175376288286628028382,249922448552426884191353136115234938850,1125472090146976587334541048940471128627731409701838822,1260164081043365354423320582969061690717506918068461553,1725635716052277872317190557748895400794567013075860139967214126309364,948681886607584879763924285532777138346639311195893445981563721585846961358184447]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4087392176037689692632855560813471213846419756743733021796341545829656185545364782767287820515883079678624151221027735316032523027358881627161200964411463934809064722670537243527694771705448605665617329982693385095752889214307029619370078297279829974192412326093970233498387498104839783286955872210758401687417633139557858699697049205252254945889374585827454853481904884037871680976998835672181213311425883953584793151762639968706254182520889429936603546143777603437020161032874113194789109831622645303057098344270904562260581537450803022142717067301124090233560774786149846825397874458398913793049302520660957065096158726022414065383260966278156104001900308299598217126209212004589164039272852258937117626159322242353239524513626792111185690609058686987591099086721413678265552589140465019765968220958936582237946895743927892003435246099300870980777203553690191137519388403768336605182573946916690015341622005832719826248614178183099197652836572600650238824518972271754120595002227326333187739204476394704468579282191682315347750543691403279742654607962228889348925518093783502150125204942472296729355626997336722265676266890942959817224197439835599034465918565136276268687992882074885662742782071675672729356237132961306454705927488536085656811577245693181957468939300645246216840460306661684668262219670936503792268821817378706175243582821219482015150241485257568666028083814225036925848420113129608184534949886145243848117993435734070202871216513376464588382449357727665103834463951332386225081007045166782219305673948825676935881420654384868289430384543899112257227100972936398715213818421665951345391991039345093679685116786978746674825599515927612924550305725174879544987410467543238360407510256580113623109683572877805661605232571089204586204063838437036897789167721318932768506915103405864410015838389603108917192126025076260777796568932215752133799762797241614613887637049547221293226861852860869517385401835265744162657147619299377668452816817830389958541621837862130210714884112947065420730509547989043507048734656281076640862230712384159248146219131674199081923005837578974957809833333313723237409489843347190438372704183838045370222086539134571884235359225872101140327498943606413715695832930008300966647976176771842703265882265262593118773261635168498681170554955969403119669082642458937601133215016403878828635715692475117005553602527311397992891182500023694187887237620128370846383750545326121743519098752717821390325909447716012936631267561333523180038475850590750004311392070741674289177569150252130464272305711216990687170351029319160501916760695383068693089164663908659617192266097186981160549487734722470443058071293362378014949942461369613621029986524207786405778589419872470467006228596211160270242399715642707016553050638035570646485769637025639359793633756603903409621135052883121061796622448345513165662337686594312853673352879453755698235596533052472575995180386208072384)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [422945295861556961450633751005170932557221013255891774391218249996,3723878398533818590357076353294,20284826335851861729320266833142038,362693684952237913229599000,37487243005998113792282,3050430544645670673623737475357,32616690140372225663263,5709682301696517132684382637595283649372758309,37192960029470452228391,3050406367162404153155515982120,37192095100816612958514,51628770170142969698828274727280725201172557252582431448801588,64475022316581490175499675575278936373,2436495720228595432264582242614,6302373027887393101596112504197619518529983290659386597687,37635645810052944601400,37634745028553745965369,276876482798848542256013626,422944291231055125896732056912651750540709587828077201034988396860,297430878387744801109090621,372357417537512892522471742,308312390563164690628419903,259946208121428378947199298,279289021235282238562312515,264782796915679820830974276,454574999820965605759787333,2971186666095715317053902725446,3464772800010801971858150985477328078314070147479287175500634590191943,2486073775323033812326495166792,2268179400643084937144448983369,1238086335987229865071686885706,422939670401349690589880558311643915666273161766889167728034619725,10304553583165017636569135665094991,10142403270453049909069244167627089,33832327020622881016240913838645586,33832128924828120053757393903427923,20608176124192823071773857920721236,10385831800987052239343518724792661,20284846158609854566378692655391062,10385792168770284373316627180757336,19960248367116178744670220459286876,10142205168611741242949953351459165,84415876746671973370733302711711670622,83086161774936595842370646887915397471,84416120006802767036113277992681087328,67131287827721168169719828957738574177,61151628056164430698994070552520237412,85080409288071160260177547784528470373,1248182324174529051580930222212465619796093981994131814,305890702577699229794443623,691534197289090749127813928426111381807466,37045548195469024043372,56249648879454869873399445644853802684448385757524841507987822,276871612173775768615231856,84416119897857997621231704809455362418,28383068265470721042672760656410791197825476702600317662719049668979237237,422945496459108248794452601093527096781528601748188243970122752375,1677068371670753600593998911891938563760510,422940876193427022673610936214169893514319483549448979979540275583,461847149182795861154800001,422940675399761215853760569269627745274677180274511464755749101954,422945697399953503433747959369848585479989592819944712170139722115,1267796893830737750308275659140,2476177510334213606610425717126,307088411101351443051356551,1851340786573205404646491160354512563904908,232515751690299296718894347528837390916705355327419711429810009925488974668175,2525695107773648283055474549136,2525695110135119790055116448145,3763488851832612035582506213779,64474454409112587928727811650118033813,3763488851832612105955277447575,302263925118853128749949336,24502408684908899866776931010027930,28383337879748340028152963172488168849985967246178600965759047753100861851,631635859755516942799583328910709858902428,37634727007558166061469,36601799341020408357279,32322569069099636367776,23319278795876943831458,3464721778320796000453204009433221371639333022666414154416014604280229,307103760629918017554522535,37487243104964090765742,23319422911065019687344,163512407106055497606972960848680133041,275666374730075200696230322,24502408684908899884795727566807475,232513763906455123176841870073900634349833876203284250958528479469368214200756,308312981777786339131892149,23041411559657060924858603296432566,2832519253416520878227651764664,5709682301697571530745411503067556399972753850,696982702843971547809843369277776825295293,422944692891991427213735880869506230648389917937533357572027228606,422944692671306090691448003114153813453373955229156462290126938563,297422760703314519340655045,2466199027616472814692344635846,760352448373546181791680678984281662909114824760140260,275658110210392615006806501,76337109623496987371672579572277937342241435701698506283688429,28383337896203586493140484256301115822494587687162877657708995848823022063,257259187630931731276062706241492962339113881777409007958872072248261798346881120773623117904289120739892456205070868782858314239]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 241983475326208758714849893249472709434256811648710217651394247596808789687535714583246425468416406939208804952006220928359118943985080292355784030103925391715267138244913056180719558769919081360134913680163642803825813588482077850677787704554483051292974773369523923603162133853282960056701580550009850167671430608341340037657556832977237459361408564757839733951929918466010908956795193461359333770385690276642650716677561478712842032625324124999938807814717782973492474886855736710853953291911343936713856733819457199776214703996228756022307658548934695753310902714338395446463374585060406556165909184158379585921914313043522125512864353411912873286246921941706343879746206122633630149477086527204607150195128940839869291868673738667696400892506269572848376573535954490281144577582130192592233536705833897071112478843362203148129230785262811790161878510780306549817627790350757694295263651326111735585829729824749163074556538999602133904708662880243347715599111121905481632978160658676330325741734852296863382904433874863431258933767290065432191812341939862765701093690237238444507569791318450551545769447249992951464335413335362475234234831995377322639259351298975490817090266757986039551161714930093367210622334379213636183451925807359692134038532466620310701940316500191631849003952985991610418672567865580825371172563249294721852436282424710143257981837531021507597566330443235859041680337026739917416904877699129991437557986241501195426109762286251854952258836084611403592458163272914784537478960538232640943852246659568941682179930007462187695120450266228105707412549587965342326298757996751741050090227435394718033887705364034700055126196105750011217689958316975677245751535813700135243450541551183929698208273818617071569800530330434321675169970763531457690285365438729915553037758657646928055349525278430380186882938208548784180557387893742794653362437087354702857184480097350282911651292951948131067658537034004488676024108485806144458363565427947277052269559776446471745118907400747488889839155044806582159180301001795009553709811548572615953749257672419163378468001839525966231395059382876792936716235581330160538746243375396073820863844649176154757281315737539815493975666905342695477560863471328451401393492328181515521379240695606681033166979305807970519327872230048859369037073975607443249910109246435156949131267357365097345297585308321186691332043346080264639219469452958983018050362208448766888598348576796900706670827272862174527289421164705067312194994404239623744274178860935734898450277287748604831625122828717264475862613124309764202000460328610933002058676534982570632822486519937544718494069334698662833779998021937838691073589936393236844336806409003390171822754174028169542244960583424261305379875560221100947848399962767731335191381669726157290666079280569093992826262785093827557050186307663710488745263892950789824561957422049631893397739312797265907553950801987645991755192836860440989349523585819279729928522678947034340116772623393625763892579101868203780980982037298156031457154319247752756398229443597179236273000046394921467703897847835859164149911106287321661514802602899805592587847254471140699271282669145946125915967243015460899095941106294195236)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [233954512812614968377731549935530975862,225993748123297664182642430146966758007,6302367043039080261356603685033890972458376068408798519929,85080896283817784868445319669868372603,3793203037191682791815397778044,279289021235262444668559998,3496097423040212474247213228673,3464772798604976382410400063801927726140694352298618664272401314259590,10304702135967960400221123665076872,232516966667292004450972276462872894786126881436902687916358832914396953879179,93911471977831183060880721312652678968428481323978,162184639830051325739460424228714718155,3367314186239072009213235209166,10304583293725960377582953639683025,1747775317402283200554601264791981019767766,494463352555136346871112663,301050571432061099081245656,85080409377227021309897257387905950686,29856974723799454220641849069544416,3723878398533872686337485448162,3644650234838854561046080103397,2773169452988929417928004314089,28383337879747938171012323236740228466304578767207998070198163867740578795,34683914569881133917164,1812555803146926324958976582637,295010370147117773816505327,187009140609789565429537681956112563432008249424265460963931927461335420669996308073948144,232513542888776142164140711695375261776830441528990180824052104298307893994483,3464771155711570783492544748206471151049719557849063447198122315785205,3464769509202677184624633671023562285985987948535935498788475386635254,4120007120223468589942800851959,30505942506474107692912768907486200,15603942083074121267657358353863061585866046185108855696015677489382139055754924434425,232513542619168447166035367661114013642577263079319273779497808990068789093370,646734919404944567254039589145038074339453747174412803516183749627,640152901175659743085419712414808672319522803711878484062789313532,659898955863514215591279342605496878379315634099481442422972621821,671417487764762657886364126883398332003379667365147552568659321854,651671433076908185380504496692710125943586836977544594208476013567]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1735698826748553560080079247894290264771132205746465320578234446764306900923588142510997398760522906401241081352377814170987895230989035101826767784694115160776462502558300340038559239158721064934671229687151166284307849361563840572805396152227014104410329506305408246420479483619649518600994681796620288109725586990990482027443382734361190951910647391462379103045208725583013365887437185489107950947095423147159811969088804041549438942073279475574478685781713501067861006029946212065235240638237119792161035035379081843472376828654137443027759734005694723485673423484446685380300393092617924233053937630366580267681732277232574837108930340005092217455973240841417850212671137682542328024800654310249300080979793503844699046610481055727052496380798469967392078880134243287643411495456080972992049080010860440970357927421625098790251151443278968040403617733638714053114871984073839688538880607852902993877827331994358130585776762356222665768991372135143181462938040206455733555992269610790855772192671429655518235336007059411493766829328728481203938558088853863043914215834695412507620606460999233034283467678399323616101907719172433311257825130377789728144006830306467516056804860980355472279085997371619631714682591233465154374375534974468902612972246636287978175705158800358063610002739017543128564758698462722222361559563419807890912381792192752355606003380209947100906196803004244575515680403467141664056320538898328738838672547332387526194552489579816387220570410568768659340931290679696993566861154519990590668825642011234017736688513275463797083501924997441871640685299216806187342141558033038155277511757735054334098772105784729727761863548592619232739164789296834524920735063381833020064144626195542891342162046380429050169956801310028133392320174895353442862667105590529097925492762331941773827294476732820535267019106041488076954759738873524421297174114336832382300194243255757790587919118699123226360364196708509693766037901768720772276044048676749599140576298988918152201167308899774039868544510982389426866941963656813375867951486068243020104968014025512765416804015968400859251345218156586541248887268301043881939759777562703979787485935428395291387150516867568674482913354090180963697895001517952567813551343390970087850945724503304466986854532162191805164075060052570707887321847283806315633752026405612053438116687783377182598569671059263808070563583506031964256759245565734242190921929133647875457155629829261635724444403863558950653433488005133054631870487348642886113515999630715506243952069964803398134733677430766656255330503730696141796994505027788394731584057249151608422343546183021332413878291620246701421530113015056943133637089201420233518655501435327347295387449219080975615731097590860902333343783344603144209647307131215847862549285629667058279531423658515568334262445087415101068954078813855686100995195612602573049896629717362624149089204732389289781841689899072018164611597382121483372574830437613973811855051326965)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [646734919404944567254039589145038074428638629380643854618430186496,673062992322083863928519096065955682419177521024550081329761494017,653316937634229391422659465875267476359384690636947122969578185730,232513542619168447166035367664037507533628118622668291438167884765697501504515,370025925411830667908519641963838934060536273666104876331892591019084224865285,232513542619168447166035367661114192048541509780335589978246929959878169601030,25317308752757668183338422135025860597452873290215405239930345402126418737354892256266,232513542619168447166035367661114192075768752405650640667016040170719579153421,56377825827973983314962,28383135660394446857574528811829771384606210061533688988266297638160704531,308303093241988962637882388,308312980876996044913452060,232513542619168447166035367664037507560863337589642449894188771208994132010013,5709682301696517112872505862614483629014393896,297423351251339651318588457,297429254335577019732665389,1257883702847407272653900194862,422944693161710642406266146199144111668131310376003799230837072948,85080896283817785163665322033730823221,23319494968659057615927,2466273990020326920764349260856,1904750941136227919184161731921757848302851546124878432750683522419577974459409465,301049538324314384410584122,31732093114755835896894,2379065194834043087229008351386148416445133983789746030946367756723503029366760524,10385792160306032874743317551555662,162184315222353895374032518914072781909,28383310928027788685982353831728826705168892180823432089791338360073528410,3070215825937757376390993781852,365111831775401148487541856,1715312117745499867762932802541318154129643734713427715792990165816522807914134377358656939105,28558900509164714169720502517015654,9024387426292149115675112204876121785485342576423749035114,232513542619168447166035367661113790564324610513947775229822222222251616511084,671417487764762657886364126883399305727419833605500830663375758445,37635645818847963882610,3464741531808479639785799117447884348313222221058717659788673918870644,3763492480381408787072150283385,304671740017608549830665350,422945898267164122033466712755650054955985429593600323191408338060,422944692965566190644300942403174835831360221182730745937049068698,696981372966463282975253967034955984938139,20203132144793169505549833758057628,188614860271737043738829981,256315297042486765380740255,28383230039961269568453144568679880387781884218630307907908239453299582115,696982703574217560394166525173456816284845,20122586818915908034979266218960049,302259054529800367040472242,2436495720818981314615835305139,5709682307680071622077958952829777549968024763,162183666145628870042725544627421127869,20609344882262342339394971699520702,18700092838613778535519005014908285244316829665311251396879760612282403613553272759487,35126762546024131372224,31731696813386354173121,37340155633507915408578,36750166096499361031363,287751354254497071139169476,308307963849053923833488581,308310325320560923475387590,301049538270257989645083847,221258367852090647583958216,454574852247034997724980425,308303093242002159461672138,425564321925098646422987980,1257880076069948437562737534157,28383270470007238369005657657328783070886884195241663844962453971182986446,422945898267209031055957028148620656765649998772599359946802767055,3723869934872273547237672101072,3169280050826692272139925955793,3169263123504034425896656479442,10304672454427731124352693495112915,10142205125085246017967721440158932,10304702149267915897954249730958549,45169180348123860828676714106913932378441741294668593822071922240698655958,26043881727983312981501561618965719,71786750255154611560057517348058440922,249922448483093774197918239283424666843,422944692965572178783311771363111351291211340672796461849525003486,422944692671279144620295920943531770368124566414321172940309570784,3763488853160777663870545044705,307090182457185464495023331,31288488529444641350885,3464762922362603819259398360919272403170746347407955453526397892863207,307103759981399656179082476,110348280337824833009084591246181799307020939502831,9024387426292149115675112204876121785485072290073067562225,696982702600533162113296851814684260574451,1904778086202304035727289905279941506704247929655027763349179151463011330966332669,22717259503954093552173531802117375,85080896313489654871773947971519685892,3723878398533872721526152504582,232139437972073337234859275,422945697399953503433480176199570959884650240015340246167285310736,259947093583189105867466001,166173459780896683451999504693614683412,1546370693509470987077466575958852003046677,16876708009309730823519814302213399,2297893584083135722607916262688,33797804220431612355873,232516414514076311482432700600262512636835586771406352718347279557020255429924,1372184672503469469728330842995368071177509,1901671768758992858270928643388,1852180768130816098759598712223,232516855888818483742431556728228548976718361433079328173369514701070200645028,14185336058316191796863634375054073680488946866994284124947200553261997283367571345471297399498151,422944692965566190644300942403174835752128428939528512662452741544,62534056977470593972421671838338225197605009543591359842290138126793066949424388314756268428200138075275331937765,1238062155109366094078000539110,28383337879747938170946465415111208866191295386218139960140379223896794602,3464762924773967288593622209100191596142117305811708709015906007033335,6302292201000083878991748290607510588240466363104110224889,307095495119478693920679418,1904750941136227919184161731921754194236547786088559887363255966435599515342022139,1904750941136227919184161731879847461261652048120509153104218325634416061639173628,2416739461273719729719708132861,28383418785920029885115792470020116107746491738409268649401498847568897535]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 95200398303765360219914312893806615858513383866332721628564379917020964727687811265599245302950025185342320563402483732220352923385123027681572472288637233632517438978972687389107049177346851605546480238842168414756601335933006336530526427900433529378229133821298152391547172665218450363289983144898838051994265843842663235723863756751484599234739403449069211847196518718986524800600771439007551404380307466307542385104209113976022409114232895973374806332738597760669417041465478494377254542479653395484331392298365620441860907655068219414368850389318330729634448899195955972293809635444321557661343300759370955180394136507604225422417098740733416193988794790353183603132666672643939204981326020597396457493808640502982372342706259013871897152824699468780505054855859826311849052031975863954590467074498157662082846007977401515888354683308726075678009761647500892677386479632268688235039356183686565747211657477185976682906983333434112382045935572587602519348886714058184753832904074981008949563529764824578815957543706810768549989614445351480287802317708132177516149406071017039194180160258696794897697423055559895018486915943584635122907388903388371036075144162804968553147367854086322350991597803522203200639818284483309629321169319986849103186099323689690228445949736962661186179321318967082961689398440114234078359142367486325223135620384182270288163322372576019680480927473739982974583441084218338061408110147466943757696408827227277728211010738698446065578938393299976138219823281355671519218121436462508690632699053970918294135981167140725315167330800678033798111261241782266478313091474605568705526272070309985417378011628894042582610022573576777156997690764574685106318166615735380417767486194433097315632752425626583773340384016299176196152159234365486434443317420540862786591748670202174752530365682587639222180640401259437327440591342280763088139105742701671545101212139846046937292427223505021020339267987925111923189745931988806775557720287684677013984394287491289695669891918715665626398447105574292320660035367797842708293368148301886564270059595851058188920885237110177712277361232665667857057699433790203984513788887869470464668321191876338497816923183435513610805080025906348428383239225808506495681267453639341904504354671333586610284720456194764780761320483726391439045311606315484794962950153146936990212703514811893160126503187352693992545368535213591093764542508492557164207807662340458770294292630040746375686696863563568266110933595815921535898302242476482821148216813074799552172816001447493788402126645022083545543080279319358632901690041035149327866404308182297056783047960890904963367058581649719852040306171512144165907142919151713857472507126753383815655947489480831404939313991910316662934941299715132851396214846178724863321263721458039074184738819360179316659975310302179840619945132455457887028975069878736762696310385162964492070890120145960040002435639839530548853567756633138436931096827929416450578535280563955764229597202867450014307767825478036532178481238443055785946179308507708942822006559543501431202976406254941491714670717929849133953149022856514526674591501019734981424262831548873205395576890186818623174173066302632432296221063907605953565919682223647796206434195476827567357441628009207164433324912862401928590750973606600157453956642579024047904775341253862537850749110631639135481031040270574504967508985738895772086229457615774557814012778718821201922049499140197565570635495435815207613585786429474)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [127825671862583124901532900621742671417935319046939193057380589816460559871427937082484388,5709682303027043301730011855023843929941485227,1306838495002627783661404677102453683693230,28383270468362135791397792768259486410833058513182587654490362525099927215,28383405259865537566205808711758126223400713991059909785863666388270753465,769322778442393051634734898755797861177823139816974010,328834907061401578908133052,422939670205175293023849709490167221679293859851819934921362253501,37634672962157171812031,20447154954256502023191889649477314,422944693235285405837634039997831144312869915471274383501921003212,3464754695844938206433307897322429027875609964031126009326487316375254,25962752060549764262578406019737303,4558181610442860249,153192557071787584220069563970539346655198344024147239165433705952197310374508705352558309,297423793991242609478182630,2525699947904433569438148830951,20284846164660682256897749648844521,1047163324440134315857146438546405416192586019798941644285631412289036138573466616903964731117,422945898120044559610815676075053884282787127413483298858535921390,85080734143383199721626390246577940208,186107497865403810928916454193563412213,1350402616338675437877422097699664854394617,425570225441701368663877370,232137076788919857973077756,1350368050162822299093746163719818284279551,19489302076080480970580036414555348782529548890811624067307246906141038711637564139269,256320610803686895212603143,32026880723170248697608,31140950614475461437193,10973240797101630572086985925557503430237103884,299844891680778949317240589,20284846164661863190820631143327502,169497016033159251158911066434086283024,3179143669062061910571241383698,25317308752757668183338422135025905503918404909662492740637618558963589348655032903454,422945295886124786802949265340020491193278551370956391157232740130,19797890041791246993900453969012515,85080896313541645766305691673683797797,1219710258334838891068355997659837873006376,232513542619168447166035367661113790597008335603512159882186014494303428159276,90621665850118035668062330993470187034183054698287,96247610126081259390007809977994690096879364427373671139574616711182075693133750089905620824751220532,5651816753868668401840614060455498674239871144542359129229894895023020439602962013000792947801286640765871944,18700092864854108284301535024887079735623263183222670682162002121926262114385273464657,34481304692310592136937383686121299,256944621566795949745242918133561216391031833671413739629152536224089698871127,102316889934804753778276327811205780566980180453209,23041778061239887655308564011525984,28383324380021116912053091480667749779630999396898005323024377027784222578,28383324380021116912053091480667749779630999396898005323024377026978785147,3208151879353126366395718568469591538624282814222457968370843629377355793174389796344251895004370928573450242128253878575371369466852479782706358036217197901769887245805548,590006568780142683783560555366522573933952642498121618364200007082124384230789500469465948211985243977201243725682516861016632301155138110675578328996521983]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 90603209695705172220403872518007225764321389344640992110818275269699807418764505902942404044436165618809214473914567667148459238737170491048442691987399766998207773723104614680564544599122932634638556559529742412111501521984331279304743312660262939795376356372476216864753570158957697922532119552140030805041261779114793502905165974982922739671104238383721167107328429083242260050379116440466031435627793201432252218474677248984520122864745809239044314980384104554277915542682964526603121013086252896435681071912435789641568826919730227985557556038029608761639794385147060040269135648863460030991289038663757635597435424349909154478644565977861122638504303428539885551913609364341107141614393593775172668931092482980462042405266457743351846846985660337210149036210012862302783346050966371732783096929227244531699022365438143712244641045851245582596153833798105490381937802183245887449147977140075308158504909749081354927177659717463822662644771208709370730083713303517520441185494673955871558942325859421941218963646443614838472515110444824015478369782417486590479849265151889409210989968577085045057455788347412487421545100125663324716550650050680637543924456787418379866072448343724810010841086184001542536923255412896802713800283018793239197500363263979564689017152492742585703334755733947418791160625075946927031153052205128882949462920937377426447676778034366913938497908320898702691579653919457324118949903858625776765146565166709620647765118070779825576258922554494445870270638030934749131396016015088610630709834357938844578959900483310081220001691894046705772827925853849454137112597172800161567313367626016305828476124611147606291363546512334012428585670135798936979904355712465436677306721446635125099047384243184634235618423432058546864042067789911329608523883361058338786348189719606934213432294454007666064311317010151761943195170575790129305424947062861154584670761013596497033727822882537474776475365337830312487961882518687357387663284403297235647591934281069515240456445024790581032498150697314235945206906944608553994840652110221399799744527002608568872660976409041623614190333098913357211791576907572648460006312752851588852991455948192645135815380627083674350089725255810907531081452747464864529759911697143603129379747047527250854235142646919763794552091215025467316320084185490652672572888044287159068668538912732545592164456380416197707546927824881418939072146629748534876737951154606881283016272758312363137505279507697239147087583349702829204506876088184609226063557215706346633972975707010613238369650902589638692669066566269042300922082945184037378477511857470397608623644799286186700478534878116099289098777645302194142279395065450942976154615465813962241584952436768961173038496238022019632279037869464729057264904164455522518715406839789091405605038470613795970630264069893163044956301015837173061678217738429525844077744753268584805750311545127930030058851464716126388462622386961019057350451545610912170528449058175236853839268018943048104552739541320182782692427532)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51628966332565355885855833772018958937417475770023714676451570,2466271569954772120498770585843,279289906697023172663290101,166173459780907564964967657078699665658,2495990595001978371718526413052,631607277945756658586032111525663819475198,903974209010588070967430214778590519933714138139240704,302259202175839136712206593,494463352555142944209479938,3090491791108113791911428483279529480458773320294729871880568414136966523734141187,1904750941136227919184161731924752465514614381736369658201913313754759023875533074,232513542619168447166035376656292331194681690378444599668949517105446362982684,10304702164988673973479291074095389,23071097846121668945087794305261211768112988110414343938083433564997775332881996065059,295012731564574960190138661,33832327020622881016240913838123302,4120010747443595235205391853863,3464772798604608487698159310894285250199422735716215237019950539778360,232514647397403838100439179894120936972559339846442577560120752246169861007675,33502710378242754947390,37634745028553745443161,93179070854981157698818485832477139394141463226714,3464731658781135712541873081007569048644380677662148993670906331441511,25962682755250377431154673724074345,1852179557138672701968748882382,10304662521887146422262257219283412,769322778442393051634734869002924514642175722881526229,10304702135969731774100334776134104,308312390509119293929662937,51628377710592687136700400000218465770632042162101208471546357,63286783102278375574802694101273592032012318549981457608052153202513694200095305747124545987760756715786919455231]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19815991269333079059480994220747124110271259432137318641445396021816536907751883339946250000532209343418110174487121539007742001384883586958433085434810823222690972094046098826594465428837474806601472103332376464409789851618893268396136828741646571411117168530529548041265386338549323793740963735936725609640157180585726576656635114404599113590012745080324146795274220206066115620690009579728354779646582850182367280922264822342379797338474550560534176512667785335878488194549429894984172252766238536222665652421805776624404345242369790062069249569809219059376690035807581322972510463199475743005224434674096899946401729340259886453363908208656649384201917265912668267266632880173436661390425699073072638013590787770315838429975947699882823633989135543918351355115726105210808900040720868313640385598110642894131669945266429735242378862393256000155207740749452402057004194887600278524143779455027297183053473115113639892005582049907364552340860135498331739179710184321881927727981785250924672325584240049098527838533936052622242591814610787101885619438909086855355742376256831092881317281107963222023116688983325222447405429710688802029408515975312484491711569554117225149113619898960251827009630106551808393757331726926723510413041962144610966405567181479689265133095211200565074952972700479097007702420426197618912490189385630687843751509455624064865768643716058458785791040979649780557389289080619161085588605301598042371507769672961484891915465103936967057420510025094885717016805201891617759644715913486759056047735740669854650608161700347231862910315529644835868412247963368440723389297332793014757933811222073518493212236882528016406742913398137553002118651995602537088225372811173608106882836928791452781789901926281691241881970616878189381031336587692054184132697241750860301781797037499688747726110679411352862210306034741710710161792005947457412759099091721941824153913508598715001983802823744419134870655270799556732347807278847864839625962151644113315639858407011022017046123587731119824239070938522682334175377492245697545087889726372192190917321622925270890403050750737358668964982761620933298508067394453038940934496477841849803850512005776648476707961259480711237433940335683999567528607022877476712564415927254848153667425358582498058416591678437222903766437403604885593715844076062301996545047842732776622731485863735437986627437478024320074931425932030085516912536373910349065315149294570261649995071360531435222598317311595335454185779329861405534497762727609447501263448125204487444127678816627217323719875926069071825229607887822478468674577772663779098576450367881217727890441443918584603696163549160474164452044920547847827763691721549730331087368249674539240642483223782468447691530700398352103733697837158298516765553439105007842767249637479015287184541543198373530294979665072275085264998186947407397085517257908391817727348297903637846876831739706882968905336622821365470870375088)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93911471977831183060880721312652678968428481194641,459410260233473144847772306,24989077562166415892116873770609307,85080409535713575534448354480558091003,304677644146900954252749637,34535439787401395219270,290170534095339424681732935,640152901175659743085419712414808672369093604070681547213465103179,82161009804941877920961803718988730764059755984442148599769932,79750602738553392507648860580476986860276451493767959346817869,45169180348123860828676714106913932380436556844006942911607982302134315854,28383000808003960835697676716444603521550477268107371823516470942367886159,3090491791108113791911428483279523998712508946559497709952434741470510099774712656,28383000808003960835697676716444603524874115283892900472047856466152303441,34978161645170424458066,2495990595001978371716375030611,1306838495002627783660961901197088123169620,28383000808003960835697676716444554512246656556878390530984157986114644821,10973240797101630572086985925539460442811181910,93911471977831183060880721312652679025605234568166,340173277405335086275880247391286582882454638647285809085105246017429332339695,41966770043213039231306987386817392578475583969791409941820050507423460346,2466273990020272877568820816891,3464721778320796000451376552300363982358236053472060959530713891351548,28383000808003960835697676716444603521550477248272524720201344997130382333,81960142549409504136519058457446085444795603700880302300113918,79750602738553392507648860580476986866327574584428962151574527]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1719808394833376351747098164014354034918462891879719780035453062573406166358874159067647979181831075499756030468923265179589721177155693560975473663529678326888135679379638323671649198394774860430317439501748479372838055739686608100488516890101884642943734260011656955343164163591579397015691953378688816613938445582944098196827480531360101681882912152509828970644529769619822221516037800873517101130220448673837668887162436136964038881732067164373698845752853898452603230605573867098697047702200896257747502086553298208794777547547158170580128885628904591327846709581002794672635527248540853137798262560441920350456515381946421893591374392583953173448794961864672212659202031588701017043501468226175374970418373315929617019096288296700383821526466902546449597127774110586434649426504869837046411928906713431238391589991895324434987404304330843223233993636141702703278412489969299488660258824027048789888989249438133779550070836374834834709190909382259586161837751465454418828378275076152747627831288422006458058088357892743091765825985124507129886784469402436084163700003061117061495773862918575581186244927772369679834410493571921913654103606212799319986403731295563514606444167650140998323366401089736395988290443265677057484221420843682449420078262349322524511422963943180248849492736398872077318596158423807947843150039817717085866773308155125473892906948988685124831492846371823652823142496621749439858721289589830939360348676703364240727017531970781687209448043954208269428151878407181685966965863490396369087295704574835913431479829076845532095273193925598925780220916380994995790835548058056232907521252345590576889794660456442261410763900916502669542033463451734916689678181229142713450729343589582686233972500344293164909660345466947544764006149810933749790617037157845600711237426824227679330762802642721136403533308379051355614713779616161589699000288460144368955717340034695105316631581460499265735851548247184061339678881914215120202396814661504299754174880602746903115521425694781421541569651032416056713892275548512007140016101699571799433920875354057453613238526022207755393515948526197431516333147873505870958301054453304542225082256340256793883138402253014554842395580191513158431900742541202473191888890927983202633012404570962862706668178800483462965339172894144623764028454181610916969246067096371751566345472392968388613263174952944068665131531467809721851531337999828756005793146558630660256771571581267147217980856931528478784144832703842172085963778307390396950127190740263644915166607874770054362404079268102103277156147359070397470471007937553886007422502695408006652268697092013179849273363094184750562731963739300511446477017506036528660786141918849598893999819270004412255683316898631907760586733629536042971616490839429652812501018522588379655997204813177335409492185526323652266106792002879226942104235402697087982055265686609858157167639463212726838016278370549524337432422088907245114476)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [78143664694294402232106898488135824263805371590646169316273152,80554071760682887645419841626647568167588676081320358569225218,78947133716423897369877879534306405569902176438062472563698691,3464721778320796000451376552343927436077885007817848938042239290354693,81960142549409504136519058457446224114634103978319605398940680,3464721778320796000451376552300360658720240064106513081346847055948813,1434201153011340787857887297540823967708339757135118081368128789034739315087764586040414841871,150207221115465353910039395593247453432714861596692620477243540148947730499920624899107856,150207221115465353910039395593247453432714861596692620477243540148947878109913009126583313,290413231791265025296509808518817257620834542673999429749384205107954137050131,46051916347564962385765142489664695865791638497929717505162456794049326101,2416734624242149630103517408283,34156746505225290970786595963874332,34535439787402737396765,696982702843813119293798148591810379394078,10304583307029900516083011270192163,35450833958894656408265357485207184768168522632863659602066799223064276270,162184639830034396645680959728705973577,64283824062560611105557475441937111596966888622588282058845515,1257883702847407281449993219405,6302292208307815094885625078064289118911906872688465325418,46493628113759558468160966864984382414434564970786311796629925314784177515,340167645135424328017575466139737843026538483944436524484689505408077690711408,51628377710592687136700401996657004051945352990871226320072157,3050356800613450082207563689439,28383405307592201038867362023009137157852183571071788367093107298351361509,301049538270257990450392552,15603942059550097890269015754257473070519699556159452210147969581386505720223830420988,4716002117999996666515143576549571256197051783432605348337585167334674235618894307799613206639802592049671679]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 564228262657268038014589254215346952522692911222055379815714040628265417108918756480156162522440034265918563651900725777091698372156374441907283696550822435861292968806993478497648714990755201177984743421328126146938721687799454700216771059078299378475302642501178402330704741921169498036612366887704833936866792958149786638469775341002078099200315735890083355979961016727355498672005463956145020267387149337868959561436588594882320481895472052497442745822430857588344998812462751082267612585564317232144069573980699890644994872865959230823780362249332190577580215856573979884805728716733995040771699572933266824149032902305087162914054257796217814944014751291020273519239396060493829062286674427302064784236147882844461143150178685402747451862930347563476607346451677730445513948841272075429302864761237203038016559838573372559403135420929357582561832827178618834964477123105740654827726843904572730991105455631881118410541104773536388375963545960820439831398189336441565110191921879144745503527104323794849675816042331290763682709280509159802097817488466083499313898447103173900330705209618121690116530718146232130339010048911997163303394840660913293075125747021590825719530141259239164057159714966004375365110843565991251696106003086565234743928165510720183739719027555624948090109095917736965062451556636724188646011335050947542000015936787341344999203175141182330350491025859639536890697797336245620234507023872061868861028451551001370621719352031124820087142929492983337141904093982831131331387048615806617796175314007399573577629549860255872221813168899115856544708043789383028897728490057730423620250798278472421893122507981172824640287010503971011907948777243207150173072813395389128159431466969945757159417469729570885041995823071388159098093242218948594910966140153863979253992104405710910585999257432548580641322084534986221444904972887312898051236930445069697676885702656010297991434063098084829231386355371265698897855243293353331012508285401726610655150599040197031039013685703876294294718640963381944290158580093913546781616232544880269002248573636034712499178265024616907624372744987559979475551491743228763118489994189111160111717961982652375830097293541417100639063057411269061918167022210354676922975892294211188777912147745214578970740993227256968377629915287024565019753789948841710603343299069632162350054140220487990608158503532701184759364181601752473912072682448798456749586173453129839042684395342495730805909971572011650151392989280088476513705669852030849100724125498353620847980000622648963760429278546041569142275265559956655429661255833374472011853563325638595533950289162949027798927658356524729131071702587421031043129944485924706197362296476861064396770537217182145336120894483691688535716706722705127090790861940330237790081358329220053656747459294346719164381920746939157380571491633633093566006529525186152322656553435761508373514373103005662362653116116270)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1377629194755591236724185251129220162793036,212686865038518680231668419382079172173,4327494379747882862337079771143455171895541880547773426247244169653951,6958660153736368091464483984750540645286424265,51629113491050126907805777051141716352979304115209923611504458,51629113404235101122999322763849466879711023640320643610095436,73724585072582178974366502734197627111705016708268395848970061,28337045515256036634448,15603942082169274498901822248662768525173837665791258705125933012433348861808635981652,24339961177118580614623372737949525,51628524925955447460551420912516866437733249320541180686413654,51628524925955447460551420912516866437731183285204925216632663,51628524925955447460551420912516866446197058223416891997073240,51628524925955447460551420912516866437733839616351539392065370,51628524925955447460551420912516866437728231517850187769229147,34683500108955326230364,34683752310534458978141,34093276356190658506590,30256281531265033842527,34093528557769791254368,32322316867520503623521,37634672962161467305826,276876482852898336198143843,301058836402119036642307940,422945898267164122033466712755650054955981802225845668945178570598,34156647478486546852598143961935719,164842852383184686497463024529152028520,77100497796108037216498384104569220969,85080734004695224972493117330371522410,10973240797101630611707111811769702385456689003,232513542619168447166035367666595759906950332236862615902756732900418257956718,25560142364285884317203354873378809444999604931021133202937465957939089516683057737587,28383000808003960835697676716444603521550720775837052940209023152847728500,301058836456188620181385077,696982702843813119293798148640189428182902,3464731657776554193689290804851109521543370561308230267011168386592631,3464721783544031229240379007216650576439429421061041230638408730587005,422939670769148619301389174123996942991563703930148418746152562573,422939670205175293023849709492161874989162422275308398601336958896,5621571819771113572481096495353085157328333774520065921013298268385276,3464771149885929878687232508759536892423810617008297235999245831942141,15603942059550318746152113052298688952967387894946689954171266571022761934783702413311]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 726012395092736209436745134935944156705162303448918508581165172715070133492993232257419366313090019013478844512938242107939860243771060424232562490431736956149652906112659628973617333317600244099883790554406453694623404146084900847505977152802811615713232566228722552324645656721857030959556443647935022296465376010858925138635108628179607092946257684175391639487331749814362920697973239342782108766507444059813623235646509054606943055489041109954072324948921384954090745183225645897916166728938101929391297018940028511048849953122453654715620155571584257945781300038832398309682794084255335737727862311764775812766273417099966375868889517594108891643477627688855752976967462236094548461206257541469230521373740417768246407761604973438604812226530546282096227153309013257582762798754118203890059322568025418565378179953007152471105145267628653722006564187388724292593759246258208792243330623295462453340167912261149063004077762557839698204470074099848854548589725452802722392237122552313648200502447391868191852813016560125783688913622671421088255380815508437483173215991968952865970366547267809332849902307880615477508745880447091215301797117468329281897311643304879423029580236726080311295388424806433121740211913789235031156947675890839359685265685138959606974678606401330554813843807679017569238301647441958569643428022647908014045464101568629153345671828667863189365286341977800030359401903921336384279803376148895640808244768263167157237584553758834013071984220203049270506542019572990686472917152676984796313367005693950723269098139468895060824885020468738794147499797996747126475739719583908099290163588625041648363513875156110342672763481494582729801184402555851017249066027068304352694852141203987873686336564990439565891996487125819551928159189196765492881088736853107227110865209953759329420442782219487491208021585140302305288961986915431520958298477517934768604110126473235465153900244659513649196692265915264473883743698446152243039494867908194402410448985497406078047318204780018429171885514403096857482535749188621871090382313308982950321673710411343219135912283194894342485422437072522224361497215429906643024771008431381849443000622099764378480765553130484818998938274127280895108414222264247289382196023713923877297663965482159633918237671828763924043242986550846019127918950719729941530854143456465437766987798612342907296810115580868179715850930215912675514034931500105153135920668344079668177468985349825890817799160052421154131955261168777022958964832758496671685309167536484181307078057121794315067882976275304688784455621184599522781004384945119579191611800298169089483192199571076766866211603987822136029279312423172467727000568802140264614684150510456556338377654009006456026860067731664637780591817539948542994041930625441260142863637519900362760956518693754263199912106962867654233513976523243167460139614904088656853327391116800216464717803855924345848469864505071344467806148568381139417318625639264738807818175671083072354227437167301593183239219093728139163944882568050077676989204113711700132664)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [30505942512520507894598563736072229,10304662521891426229021343541243944,6302292201000083878991748533996451222306916775224728269047,35450833958894656408265357485207103091759262531953200243856551855891722501,20284737160649179937807856760140039,6302310171625420832586843373109969047574247011453368709386,6302367049981213082237858907028198206063188193352212721933,769331183504126181747780558426066603926965732024693014,51629113491048298603484195467588470321905351028432198056718615,12668358732483435236403707635035471379588886813,23041778044314926414897535674626334,301056327482821820817912095,6302322144247012275083209025621312606766900095377974145312,51629088923230987401666577281924694431338939886449451668517177,6302292201000083878991748290607543229237595949293586100548,3464721778320796000451376552343927436077885005399259393010239617872197,305885979634683029872816454,5621571819771113572481096495320387473316275548421205097253809156960589,6302379014197564363864451785924962152464808478246878064983,2971186667128732985179490136409,422945496385533496690882176923108168015559424712978556049612517723,28383405301005160171791283503209103513515788608133028713495109169482314100,51628990822562457322719499114916777385112533777912010525553014,51628990822564284511976595522993255972653484948763641524957559,51628990846509527338006108934842428271877065942806440309076344,54039594030409548098977467103018385219921203593243273981997434,28383337864937392573578661531992017236340009428802305589367797507643847038,318456628403460452471236729856862373541184715694930538672286227215477776494976,51628990822562457322605160916236695380439852584075392682733953,210376411044994249552605571,6302367044865957427802948883605517107352109689272528187781,37192094951266923753863,6302292212327792053088401212414172353394880430488585417096,217630704895485827718132105,232516856225860607633227052757962271737098476361598787119175442545601584476559,297423793991242603572081040,3464721782740194408182172360835305019155941629315057693776074579030417,3464741532411204035959571088126867781394253258299306248180957900616084,51628377773450776610556729816470897791031693025478512014176662,1399409924938080167488070440100663796707736,3050424504739119251528302047642,2832481768008691151386056274332,170823972399068558044529208828559405469,11151712112846476792593413095096084874974015902,1904774467699542311440290481528309971804462209660970432367637565658330697836179880,3464772797801262161003867170312317417224429221869562782457186485711279,20690216989249354899680421005210032,301058541308287835116974513,301058836402145420894843314,51629113404235101122999322763849466876084836711474295414895028,51629113452139107315507817756886811366740984999890375587312053,1383061744543870982590090317456573585732024,20609394366009710620387681975120313,310731423965038532850397626,19960040339997728289533482445877692,136964219190673426337466487277877247275345556001831132010690369842966474394163791853035440970635096971591835670141870014699502898374182580735]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 13187896934066530189619536189030168385620305060852725371212302549718153575001206612315216560356609998673644904054259411571777923552553550838266033886144523656806889507377191962606666748159784503664197246418313797348166155243191790910745179328494375864240403059574785858185432172963724213786578054028165476790141531987990169661433506488105536774860000770785343417327173743044851741375236751097953210259307007040870982908534003161904455586961663137921499930724998369437846716967294897880170042666298632861824377209557776764797094612373659138750585869635179854486343666013166210019791490343164067025753058115149773931084125438633177256199022741983589173250534950663494582351607742586756913117995666163349451265945864127558290694395513618612645454178667198345563202119013076783459409399923935538894041654807414942294852854179248309493757569663403067351716935912279624436143862404173686548834716292899335819750527596129858781262312862933417632660240071930707611376674948830355602457541112955586980716877503635301404975826661544989303573509132467339974924770240936603891630902929437917498773247065603791669267760555189871099884649853528200508566094452370327356994353733789457254509589026579480149471045683492099804947357266437894550078238470248602776197966074061908387912617178670024526334475862570636292997731704817345494414371630129598858670230961154155471094238318288039548162272211506249722829426806117682141101254420793112945261144727718645233125606922215380550735518460284102006431235782620699420475589154441469581724640840492823621663636460239250132327179404088371870737475333361858417576627262298454588846007909273242057812992150676732709793687788402899504830542071497650853132215376501068658696325689072012120351339284884696457398938966371353245621217212626888708435980665495773137333279027379973120808761050008447942658660341624454328679197528852148149434110558911040141989607596950526725536385073240683569278817522703470956490972722373971992067939545360166384352898062423700288426306969490735225044521110404418225758285206884895208774707273646353049136754388903476393489187447829762033860621237151803773623070900795013399079815489969044762542213804389037439868830345248406629821679369251233031993469733521895459797206705438970805862021629834222690478987037713147178025159906171563374140413913216402596454093706277025768921094889299894393009242613766269933033149214910490841701499461595906582215764596585502418748719462213019999251218845721098136241079213480078363866459095715259818608323237725291611848355044667675006560175420854046680307263941009318649315300597656720006826417715533392376030118208531298838620000668508091896474267497683451711766082688227867989914956951099121988720217112327466539191042290311795785330788013272588656724935054051760855371516039720276705436877898653123654787846223465837302353767547954884215625791011645400683491389847824313820507935785242499089115206565507609485980249250850380191887180093976824173811104720138703811439097223798648032366432437781113744984273172184175704870429016999244746114751086363755527744397296)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [422945697007493948399610452081454832569644310354393897519874323003,51629113404235101122999322763849466866411658978799050577162991,307090181988676964978176754,18743095767405553096919518754419443,2297896008576269410524477960949,310731423892980938812863222,28383000808003960835697676716444554506929744573738727039260832357477921527,6302292201000083878991748047178980054237469483512906920696,6302292201000083878991748047178966753691477830026532762361,26566248156187234841338,28558900489821015503961362915046140,3464771154907954641788202545171902310496361989307952597386523206660866,264782796915679820830585616,28383337869874910827019229162181393770847922622102662320783635930309636882,3464721779927856665312301578317699943553031115852776604721213276074773,20284826335856732030056890752545558,1388517565883211935151508540808385117565723,310731423892980938812470044,310731423965038532850397981,51629113449147778839300792209053468968700967018188461183513374,51628745635250732758069009420443016522649444116502731946373919,310731423965091309408531232,310731128745075759459644193,6302337110022618812215981212261479244730374351445554541347,310731128745075759459644196,51629137969072777512159727907948791811715924015170088483599141,51629113449148874965528790386242121732325504230453203132920614,1263255766827695813455123735332400299160360,6302364048420798095418569380192275137726687227888065229609,51629137924163755021844334937346982143519377261479086859399978,1399409924938080157815483147394946203956011,28383405301006165292721629534403487868645766985711991398793377405409342252,4129911850349087022102288151341,1045451121350586343503606237790802301072235,422945496336508605525181492424859334609503863812062157222553498576,6302385000508270871242804748247752355006184585058116350944,232516745811392450902276950905895409008234198795257431327944192904654952510435,213351479175073726508293563716667061222,51628745623277015218826254537329777609413116407216590604907495,36750094003724708787176,3464771155711325488412610799783811062963170461348651426729283633853426,64283750577603533374234503653227342196923325786631917561459700,46051916396936526980189980721935765096742209548897161476496594197147300855,232516855888782281637662519146923914231608944882704929753839154269118394708990,310731423460564987855549439]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 175310028714058386094624540157309488973995320329769517348208295842968652324135296184051800705996243518459150107285533666129496184782687826717089668759503547438927865080713615855712224387290545661847204069005011812088053423930344714503455688169699364413922424437145576924474320065640024961718660770764324746268574986789774983048411527776120899880982430934917066535769922857747012966121194728477398891965863921454993172527186903942705999176985342674356798327107859929616102527733788659450878636902036904309215706699982949478404642859339154240957709697456008142300284427876798308826541510247278391008826101499098792389147991911176268568118218998847165657821868841685110969929281384067530538541426010078039478822741171638359563829184902420995901925189012780607375438668160227710811168175534745046915195731960248263641787235979015288811503076667681407970139068762178452709805524931000225410408307010301546684605934039636360970336066256121220557439039629412875021324114491811138579308698523646054403945467565799483289565392470365466354210118749187387032648877718407835510733897370762795907003296193914580179344950357369707164450494793794905778305453095423171528128853442105609808592877460178869759832679281516621414121845110675792258901325512655201596724003138384920018071407092604762701100043694104279447951782099412389211005976796634724685620433226162547224001539653486633655606235671679643462432623886810070635934498962998815529545614562753606999315437691969291139467223027411098135931739370249174297148932069303865373399130818353495084659307827591502100820556225488321624796280494601868983246161450554154168546503412310304237874854902856779481967949188915383016208463022548968033127918952511519700587124198400566382255241422522071016744503701809200504306119855366920523977869032722841602613813421136540285272122039846315435378850727643656132780406308532106632098046369592513577346986911983373721773667000400770897503970341667811832714696115477152383923413056516866637915804136639836846725619322301933750448087162430297026829963950153716565353146517591705228783954307206299903772036151472948863327724443250645288060502856355174786991964130221660225659776037724900778837617547461173569544034937401687316416870578789219253536863418922211108543854255927569899392987353252062452294654305095883106366169231681175176653725755504403795192518368948053230917785471945271940814060074030799546416890484428116543571653219238695213984768610533342010992910235546994099045524364411254189553141289778127159394393789541633435409604457559441228724711512692976658046482117799725295672011078245023610012119182910740493632366145617487020183019922016759413810095682319076043651584709196949079356112775032898522758416664559580808856834152500978544400650440571964563708020223342886297995326451827942509824511218797166686727539948932293883128270377411456422655086312805558506567418321644307405433730209091826801350636374859360819372042799295052295466121365168855185409044929884)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3464757985849128030038837614584773895563208999068509588942424756368384,769333741131947951361526888070247573650039398588658798,6302385009644083379478902892482460761904553324744097051892,6302385000509118326785597857507750628752695594495363167590,6302385000509162928275994918754033700189240891218375128545,28383351372887316951046909064300926983983156460517148657272669683850851810,127827007758734569724724188900551577600775557493136889080229242983736590948619959294932455,162183909574165449117830581109484402153,422945898242644202879551539634373715830660547934294190510411527664,51629137954107002039356281611720873092013113414819688633251320,1047163324197285870275202041870899783757508656577708053140122592927506776715852126457798505983]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1423896811497328781096672620116313024487508540406259640463210409834002075602932885656904541133351912274530070498593065073702636641664789555490738219764165951868471613063983565705079803638963089863895506294598812905573425150126260118627847337076187661842753644442933257275457359529886580542595620144236134954527848998366371029382312887369630701186137312494247778997565852202576235343712851656289883084758927520003963973580547034363549140266813966670977375402552062536555305551625096786198393593621227302978945136518579168794929938735915110880529551304217750566599485574486278350878896232050438402269772901888098260474546192477029106708508484826151810110300948982084832595488630630051787400508114083792415379381354548573288544609072667889723357025144238131122778481324874576409674770788098685664043980436373369859772659268138084590391788593853375680684509744676055966557772853878793343100902538871921333726335650350000329442508609522423249952985407246320666685261118426000162810689981817549305156207957778059961428376076751741976033773219929245426602717126654309293149128075506583664301922334221835019731249075666363762956081223790612813917449363355956858989884237860945329352459360325028561750338172687010374727627435074963861030624077677094506182371173594039582316215795304591907402133398206501103233258877035628925516827217612804670465508707658506849899972300051921984545449979025024981585356741763297583611133106670184725689951403341171180259194958533855712200144518867383870861980910538731495784516546894743017354903272561648160045189691696509995192620755398154129879083941261986793809455793743404378182250757160140310917654624694002277599299222586819671298678849073908071607276413148978304877612776057044599682604090669042520700586692224591073565061945060672035794258507796219803721871433134356455845348010795920967389100646292017028910531674025444741722573167365269309671489833969109275458564047336386343701552834121504665807204251701217472010315936559130045053547760948025323156753922335134824699949482697641867506523055186851730656713520646065587767439446847915848396529080330388220168818778978197620301066393939239823312895147207187772744316151815100045810653110789194155224113662612364448491360031889306357162072271753689193604533867080372458344550024880192425380733906686042919707625811460206448662224317945300050777805511745753889775380495189434564851600813582091707318169768292179411235329494721479177746876235110153942486494501646312263269729974760814887484507486228222225727937715874786583790148077162901421396635606377824251151957266906005776354962011228040040618819294937787001420346318902044502866423457530717905068376366816644568762965028762896758321341303532047312606039040197666494980780879727703991026149462806281022288556971184240411223575619195973018266201602430747389651796553951218436394408003651696150163896547245206790532455597981171840194617851038806)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769334106507357284087256438991453833971094508719748795,769322778442393051634734869008969143740259866020067004,769331548879491955007149582542996580475810110837798589,422945898487903354718347945274514722251684282290224042580890793694,28383337874810419378052500161191879027570679356490792987623336125373265781,301056327392686045588666309,769322778442393051634734868993250746325567499622856650,232516745757474202469808614309591496346269159751419187933642204352865000404943,20203181667233543432295124674459600,769322778442393051634734868993250746199455713866463187,3464769504380833104083566891560348084436391959389004744554467686791148,28383405307592401734372633552451984525750048268202214259846303499202738163,232516745730501090761078390702706038558115113884526835550766983923952924932095]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 36651079068650291257082353776776080811596002027004160740930147080974202972248425349972125185592248376989677108643150914021701184619340156152532080000597935785944967511999907218927112620103679461409285367819341834273931566137150617758552486270198634261614627083077107361201610661246676251451142567472813953929275356230915637911995093931215221806621466837386669346249877944512867648944551384326773335361649980303791710811460150943357753452452128843169502262242012980694959753322433606766617693838064556425599763036994097530352244907045191953714493554545019568063541953093674274613803170646507765804336937308659965557092054434473818003923259192287906957060715165182329223536393463771466809888767946475434357146767446198412153078196816010469005580337631851254268409041847600694644481889177606407604681013669170080882202534065078423206067976441050027736650417983113481680584542457713170540272852322626283439559691474287714092171901065920483385619561538302598845950233249057926713129939348860987203095746270749966154506048025883184449432057738436082167750566408825226900048994667366622658379787021947311133192927119556355808950132349683128087917060028693541436935951217062300420745191681177522817405773909270683636245072025044103095734734341771896543710189148689786083852970133922750305789021718507226239855832381105405746095955703624726240481399208121526835800997026620115319274601288428697379471229136225201878465812686642111634361781785976663952877755887197437589346558875029554295636682718738957375180767489267146467330538876037235791148932748821709322330050087813583190101005268789133363421721931923611815205615464543642365166231189949862759999750085026120728589305853004215525087967141439627684776776213373461584512984167355992785887513437595960470225015480448193623211459248221586234881150581600089710124305127095866080506863615533318583719454084628832592988040545822448198211106496905023774829843083558451074550847048685112005041229534382573403180010697409246434582455782339429992434607926092894618800862617559444580776325070789566742457163128386801875799680425585385323840762959085765107089174316228706168406684798846853902960965420514411817929432158784930004941147473857217376631887279371943027931697764618510174217088414923999095115038482641895300326281359581692798848309976042858270852035949239459823488753840403398977269826682613534820580073748744221534644969908948894196123374843670095276968836124815395478434093765965295496408867506872726675973445043543459936763137762437305045966806795267000389826165087755057325132585618422484853792275996935313349550403830181235749190406590781201813307524508559269678385371571365097381672993754160968619469332248319791767997990421404973243507229082314278890430708089620705935326721424756271571977874382516960604292879335529434420167014149871122152763417123018883667780750708141956309005188757684245975766135213736)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93911471977831183060880721312652678979425746204964]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 293 s20 14336 (Replay.Compact.unpack 293 14336 21733720863335414045630485381795070745658891082143089121739439791281145061604152519813913776784240413577251595963725623482020029426976398899260766067821712855475949662537292698901505811124782514682366597495557397175966684806228769305997769019817038473048941669849150035161384780575690834235896925997502442375874911064970697548464412071941025835269440775992485502101887410779058792534952940531437996577199839703277242220204354112143511079365075517378185312868647217966889109620481330634624982506644195845297782534706221570972728190779522084211496414012341131778049445714173208037570854203320703523795416968365403824954108288958205265857157730390362800215576911627845809704502377391356980796114974785852580195542169790860795263500059655477043684119932157441389565962874386553865147487854256006699116802515042209409918908022509654918819909224772401413270579184843018297528444227139537003817912891892562782756916187616017249741241613669513873127193302931586613540827114109210638459292257100321788790792301526258657642838910345887665445229794878429135320035453410814778115956120679348136918327574890480462354067238388821068048856350357249000312325886745364629725698497702413745465206704420164992132363239341818829673037001985474539915594002055061039981056984959282061807181786841298813557815146189883658634705363834861961219128092594800776853854536345993661617115392418292446842149244614309405832254960352436980484793719376602066813263402722947070685559155737202646686943250482314753920847391896099589758455175034688294700351425559583990308497376842741360407205509783709699897595853035502012081448573836183025438116922542367087311916802250101045577652681473252999827691977244621021446023187026734195543449527503036253804167357)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520778131689367454607887610561244919013996001223516356608000 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14628
  rw [show get s21 14628 = 231584178501592337520778131689367454607887610561244919013996001223516356608000 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have bit10 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520778131689367454607887610561244919013996001223516356608000 : Nat).testBit i → i=45 ∨ i=53 ∨ i=58 ∨ i=97 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520778131689367454607887610561244919013996001223516356608000 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520778131689367454607887610561244919013996001223516356608000 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520778131689367454607887610561244919013996001223516356608000 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=58 ∨ i.val=97 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
