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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110512261111941))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 24740957888517))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 112709673787525) (leaf 7527046286980976582794))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 28039358603267) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (leaf 29138736029715))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46730922074131) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074))) (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 47830433718291)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 84023517546408279781031942)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 31337759285257))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 88520954929289) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 50029859676187)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 8043492070650799079562)) (.fork (leaf 15944730714125) (leaf 51129237069837))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165839))) (.fork (.fork (leaf 52228882915343) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677861009)) (.fork (leaf 23641983311875) (leaf 91820295217283))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 125905424130181) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1384489)) (.fork (leaf 97318121824421) (leaf 128104447402149))) (.fork (.fork (leaf 97318121824393) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 128104447402121))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 102816082665643)) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 24741897609229))))) (.fork (.fork (.fork (.fork (leaf 59926403964941) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (leaf 91277957943850287122169894)))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688721))) (.fork (.fork (leaf 62125695672337) (leaf 106114751783085)) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (leaf 1466419))))) (.fork (.fork (.fork (leaf 63225610018867) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 31339638579221) (leaf 93089501971846011145191444))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 100617327796375))) (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))) (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 66524279119897) (leaf 94300641436780481776779288)) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (leaf 101716973658265))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136901614182553))) (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))))) (.fork (.fork (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 139101174472891) (leaf 139100906021045))) (.fork (.fork (leaf 139101174472885) (leaf 1564735)) (.fork (leaf 69823216607263) (leaf 106115691405495)))) (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 105015911309487))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 1581121)))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744801)) (.fork (leaf 141300197728441) (leaf 141300197728433))) (.fork (.fork (leaf 141300197728417) (leaf 141300197695665)) (.fork (leaf 7121298999747529801888) (leaf 1613893))))) (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6107537483) (.fork (leaf 7181295691) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 51132727140427))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912724066449)) (.fork (leaf 132505178546321) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8855446076609906966672) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 51133264076869)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 119311307530437))) (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232775721031) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303)))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187708924056) (leaf 1794139)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 51133398294557))))) (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 139103053766869) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 69825498701915) (leaf 69825498701911))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 63228831637603) (leaf 63229100073059))))) (.fork (.fork (.fork (.fork (leaf 63229100089443) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 134706081079461) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 108203214782563847118798886) (leaf 135805324288199)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66527500755045))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 109412288176133265261609002))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 132507192090799) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))) (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856913489))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419363565) (leaf 141303419347153))) (.fork (.fork (leaf 141303419314385) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768189) (leaf 141304224653533))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926621089889) (.fork (leaf 141304359002305) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3375377) (leaf 3408145))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3522833))))) (.fork (.fork (.fork (.fork (leaf 3358995) (leaf 3277077)) (.fork (leaf 3326229) (leaf 3211543))) (.fork (.fork (leaf 3408153) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315)))) (.fork (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3522847) (leaf 3391789))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3522861) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3178809) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3195211)))) (.fork (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3457357) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3375457))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3457381) (leaf 3408231)) (.fork (leaf 3457387) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))))) (.fork (.fork (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15301640199))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301927012) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502)))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 647179) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86871082516496) (.fork (leaf 95667175669776) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 125354526933016))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 86871887822876))) (.fork (.fork (leaf 95667980976156) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196)))) (.fork (.fork (.fork (leaf 125354795368476) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (.fork (leaf 95668115193886) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125354929586206) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15301640271) (leaf 15302516836))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 136353669906516)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [12, 0, 24] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.upC 11 0 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 0 [37, 44] (by decide)),⟨(m.upC 36 0 [38, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 27 0 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 50 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,46181904453647,151735020720144,46182978195473,81369497767954,310099059052563,327691245096980,362875617185813,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,59379265671198,112157434417183,332092513292320,340888606314529,340889143185442,464034445496355,393666775060516,464035519238181,94567933251622,367281180872743,376077273894952,376077810765865,19596021802,23354118187,27649085484,55572729902,57720213551,53959954480,57720410161,62015377458,62015639603,57718050868,62013018165,178140481753143,195732667797560,230917039886393,160547220000826,230919187501115,230921334984764,230917037920317,459649822396478,477242008440895,512426380529728,442056560644161,477244156055618,512428528144451,512430675628100,477242006474821,512426378563654,24430153799,28725186632,398961164933269543421546570,55572861003,58794086476,63089053773,55033827406,58794152015,63089119312,63089512529,63086891090,34536232497912903700564,178141555494997,204530908565590,204529834561623,169343313154136,459650896138329,486040249208922,521224621297755,459650894303324,486039175204957,521223547293790,450852653797471,521227842523232,486039173369953,521223545458786,21745864804,25503961190,29798928488,21206896746,56109797484,59867893870,64162861168,55570829426,32174977212080062009459,208931102888052,477245766996085,490440443531382,543217001664631,477245765030008,472846644777081,490439904563322,543216462696571,204533591281788,486042931925117,490440978436222,552013629591679,244119770468480,543221297156225,512434432610434,525628574109827,543222907768964,525628572143749,525630184984710,552018464051335,521231599505544,552019000922249,525629646016650,552017925083275,31947657356,33021399181,31410196622,31409672335,31408623760,33021464721,31947067538,31946543251,31945494676,33020809365,33020285078,33019236503,26577834136,26576785561,22281818266,66311590043,67385331868,65774129309,65773605022,65772556447,67385397408,66311000225,66310475938,66309427363,67384742052,67384217765,67383169190,60941766823,60940718248,56645750953,302267762492004626020765866,274910391472299,266113224183980,266113223659693,266113222611118,274909317206191,274909316681904,274909315633329,257312835670194,257312834621619,257308539654324,556419732115637,547622564827318,547622564303031,547622563254456,556418657849529,556418657325242,556418656276667,538822176313532,538817880297661,279308438048958,266113761120447,266113760596160,266113759547585,279307900653762,279307900129475,547623100190918,560817239724233,543220758712522,543216463745227,279309511921868,274910928015565,274910927491278,279308974526671,279308974002384,556420268658897,556420268134610,556420267086035,560818315170004,560818314645717,560818313597142,552017925607639,552013630640344,18986355933254229854498149997875419,3723878398533908715133967536349,275657520292919820109484254,33946116849130403926241,295012731564574974149791971,295005647204103767823323366,3367337155829698736959615799527,1851340786573205404646491160354512563736808,251482546378130106297258218,30506011840789485172599468301488363,311907879299243541086212333,23909610725211147210990,2416152816,4026765554,6174249203,36780085493,38390698231,40538181881,44833149179,3490025725,4026896639,7248122113,11543089411,37853958405,38390829319,41612054793,45907022091,120960507810060,116561923903757,116561923379470,402469848453391,411265941475600,398071264547089,398071264022802,411266478346515,402469311058196,402469310533909,411265404080406,411265403556119,391704363136410020340699416,391706724319651455163306265,31289353326164871090458,394124871286943072905269531,33945864629959086248220,191337842970909,200133935993118,186939257491743,472847183614240,481643276636449,468448598135074,226526510551331,235322603573540,235323140444453,508035851194662,516831944216871,503637265715496,2525699939344351588937154498857,101210296619,37635807919851809476909,257527913381994995692802351,116241502512,19797899952565706490440786109403443,111947714868,110876397877,295010370093067964573847862,295012141304800008190693687,114094936376,473913975381508598435877177,494455678061052546466844987,24339961177119318538449310005236029,22068380863841420033864592079065406,295012731600610359648588096,113021456705,82956423490,116241895747,1911609144309427916660282003781,102822875462,696982703006230876627884922821027457634634,1911606725867474862646328332621,301056917940763964056211791,24989077512599129068293972283920720,2416744296976998214624686018898,251485055297462513474867541,85080409585215455019622469322819801436,36750364204313750999390,85080409585223917500413821525277938015,278084965896596592349352289,2387025268239992790898769662307,3268312835528038054057002471781,102286266727,113023684968,297423793991242605182685546,28042366043830084112748,229723062631056051436032365,30550979072081988686194,30551231273664879989109,478750269027835068952154486,484784271504135513069195640,102285480314,3819501137640591740,112486027645,101211738494,3773396000105323967912179667327,301050571450086497807700353,308304126367774272855937410,2525627403204806843238224007555,113022505348,27747218134252147839366,233347625940132953938497928,105505984907,470277161668759962972721548,67797605706495997883648211980384342416,301058836672367999631790481,2139382857244862184151906390418,102283776403,2416744297419774144189433155988,233350725533615477018628502,696981374102704108421036125896660724355480,27009186215327559356825,105505788314,3723877189608053071708579172764,461828407236833154376339871,3763492480381354750471275680162,10304702164991478401066422056653221,111948763558,301056475002715806500065705,10304702166201142054406405964435885,102286004655,3773395998924588214412358717872,111950074289,4129922732009881355041239863730,102284038579,284130628156466261864092084,3525797111177821447951515521461,37634727005355653271990,114095002041,37339687195366940021179,112487010748,295012731672674566863458749,3723878399419406515654096589246,2357267556681259363553881133503,101211345344,302259054529800367040696771,297430878405763610013012420,3050428136091370625695795515845,3773381483992360453135567819206,24339961177118580650671964993720775,2436495720376259463441191571912,36749283289814641971660,308303240906033336071000525,1822452069906183584195434549710,3763492480381408740881655828943,3733781915305984538622387294672,691534197451538212190534726467527252087251,3525793483219698919142050632148,101212262869,3654553756333927461526159757782,5397422868257550026249611619783533401472405978,29856974740725743986936139547644379,30551285336651353068000,5397395638355251557166957296275062692178432481,2357267558304590876233798455778,308312391481982579375968739,99062551012,301058836456188620449812966,291381673758449879160754666,4594126867935236590,24989077542822864908519858592584175,70456386216624323759461067773664432627,250276129730064859008012789,30551177281039104840183,23041728506159402222755218484400634,111946928635,372358007887384040822149629,115170382334,310726996187977104564818431]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2750546882201205115533350705349537876610894032744531025920747186979653436286153739557435358602916485090626179463671749727161946270344689802447782830535140172488974954636098675180510791107117507534593818419362075649981100873178898486365431800723555018514796024542227553029417516874750507234383483713141169184788407957018854127166057077821168121900908258517902986793593013419056430258887555074675821526234733626805303123178099325274338398626345805064375567768400941584919382977410382189432656499177556460361247738091417652857982436911686206614801284742334578244395496048899957852243532024644524765874709985689347530037515993257424135793371823339638507059909541499234180303352725480925600331999554268522463584261530964017818918234555305259519324186407735511641448846197826144591519613858145376593519752514480979890750487739361196395533437696561860929206741754601156824069156810948439043423629048208046614944960480364441583774133443936483370569623371100827264239449485676418907365171598544230917099773428118730401030852972960762038358915749601749801115465433598366176464720232808394129729260876312609388449131698445523530452493549353024698452986760058361683878357512407385893268133544602305179549276061016203902713675072169731215178297541035934357709245688644195365956305020644475387748825384965571864876305176668116451458205020894163545142426357804332834358285858112232557491722483201018500809463906771403334919434998402127094446240760366870182890496557571333761976880054077896215441350148037999947498351124733068835539563494716596246666298070103230725023224712489491558781809720482119695346166415352841614178582392674544029754429041523594930120720689412738828934531051306585554196390810573717346732988235297149687871133933839792519048770286195475097700020958206084686243783972833883000671618186243220214934222804318978635717056200284117134953550978331026736878831073529795866360238057894485922588337699065317015528441039548401679037140235359165048826004171724800303526869757248474304196805235517834017948799092603777707190648282557664574602178800925125156057961702686245237567349460997005213953757531765909277361190210748352528638275493399254861593493670637313407748546846337888882779404696222384697688880528853562561594736278364682496281759304028338827086169668175747985232595126511944951730856543567848812676185772928454082242806412658513296782772078952278823729791816575165369992564962509302574642485039331846495782036670214816741734228247525197411808481057269001951511336537441448727779049464855447535820394569712665121066374756465807817356463145264343422583932031939668192232647991651890968420418512108696380693924526756365867836598095939644842581769443064765216871486887915561782801732932656968570896118579508909808599068893777292272913294070439651004951000451180821472945974395715913048515142435129865958865518011591106955204369976173872874089190626967339032765146296672595966409759742267371008593037978080963011935065481594500437267950292876993649065606372116067423793945114022696503685427748947180044516449284073894708617157265024854440281144967840183422289433489890049712228045729484862277160252070502447496570965888818716660187300237712594036364545438804803142120957624737714748844360672725217418708228104148392104942107790152643990264674718646005434639357872200192203236907097838718458020537835170168623762855904230752060988503051359895344223900665041804067296021719416261627734989048277696659517356026382693641930643247698151024877271054841938643790134812655894318266572995586191825610210749840948542773841847671322642760161512645728677528581147721553327666921493949311049399603064625207805978893613423599850315838455091187583398295949612626060340056234328579602437938400149631174111517158071666659537800264968134435690436838624984643356916204504856489522235957574579912868042275857146485262104594742661199005276101868720956847535482918911127920523531829776030992880689554455114098809593837190642517291472398514015594287749172271357519562976018578908387815389853329392916926682813671454384668640277283347601417809891194534516193102629354706865436096834164411916101734918573224938922233718260266323350816623408494220101313642488812478609670114452420328002201548847464958479054120073096886210469132956311825748926880611837476491908753533150100888782847447053002542707955039483877802491036445549582728424533711900311605485596835842)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436495720376259463445487063552,297423351269384840449135106,461828554846790351815905796,3367340786149004507199608328709,3050356800613450082208637424135,24339961177118580614623374885818888,23041411585044945912668983036088841,30992789678531565876414272769593866,30830520495764186554687255288386060,250273620774712451441103380,116242420276,1938453072505124126963317885601132298506808,12667950414256144000660689291850073084198294082,30506011840789780536677421177147972,93911472059502939292849433792121578991032324231774,479948568225676996370371168,301058541254246842370396771,297423793991242607867564647,479958604479581744309408365,400169500385016218778800750,70457359891139638563532955323616924273,115168023154,30830520495764186410572067213316724,116242682485,3773381483992360453135567295096,3060338910847023991884305273465,23204007592447390939370031166296698,1938453072505124126963317885607733932200625,769328991251708297683112395899183363910372136305726130,30830530399284500837764636974944948,2069054381149924479160080175715860891472565,308312981777792938081489590,302259497341767518455141049,250276129856216231750963901,232516856158460739960597339815465643290030157260385681037016706092666876498642,1904778085650110381757213407777275477571851198992850391951618312053052760516367062,619653683918990044268588027449824027383851279824360158,422944894028966180260815549742695255160932109536201813238245397236,3783299521304960605267365434102,30993572113456793364480713460519671,101209510680,422944894028966180260815549742695255160932108208036239931157680975,114097165136,115168154449,2047375332365407694500056957029573159162706,4129879201086446822857483096916,233350430241601706659713877,296214868171627981108876118,250276129802173036222518103,30551285376239678165849,1257898213499594034883698889564,195868859424670205243167581,227305210955793596409877342,3723877189608053071699988222815,27585315141253940271372237661836129,101209379682,73924226238892582595220870597637931980477933076681959094588265,345595399668955491514438324787645984333631903577886611220915077695572930892680,3464721781333951964986644094555083119914324602676864554223807264887780,1233255646859259670169633749572904919318961736870499311,45278920799513965974529354098799887661337279282716797977810834161757754363,1047162826752603006519975244607502109203696943343426077478944683114789229499905191751973770239]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 91660520167397181407743163093351511028948395189831995513648370464521221306313987857656940000507138208195706796431378080587768094888021577695469576894906801120358305198465945707983699557771722196577268715911436770619595044960980820541256728715534234407887304344262533799301498809078237250784774038692052313908550211156743648444032223404990407389220054231827229403431972832618343076222245871269305490401541280848782947373652489438985409958177653453985188411697448135126488025440576041698022593658798419857299214841524901450669961099094888356975206434767908495280801929110967880924485127380466281789285275839087047002210279129009715015852140418013950666054428605510741944800998990952838837684628095256513299244839169329685709397761265442559586675231880411220446871861688277635839028097393250660025571128269562310411108008185751873054104012506431061084750249294988893130771914076637318759317308128197397747855979746150208288475953039111139610848004211262615254005724860981609962200882054153260467379164880939276013121154647711216930831036656925605192663174552988452638830380122333595157182255767494068020953261199514921265304723292373559538639572966199930586460356986550144226257691256455321180144692883903606562382152757308385586071983092342696304564949181295200662487283300741835627440904261920783327010715561724897948039505829486458506287719455238255272894198146754651932790534859831563613946049166802780462278804434460901196501744230614975901655050906281472424505606223047133512311628901043037317872932817486774801564667143939244293693380381487284075496713338047395668916909791371353026991536600942643321108951476031062521123560070735235070235342415371353672090717982067316601340053350232437547650807798318424162098650743693821311459846420808551878606863203129433345365266860079301283352631395778806879803913171207799457192529182100073586801011730884167877522673602404563726720863960473294507695395502424020698657293181876451841092049969099244587165722686828941354750808149010304130457318809490381361222266548010667661128933446095168354013905365756650235247365161602933456612257663130145244079803541876932084391735225214792833312824461697597020145277213442826150542900263074772037046187818292995635722408405399304598388138726347599662569372965073181758987598821030120836958876684593899512095459728273984823365042684547206589747045003062405171724723698243993830097207238575838325595592881875647338037420943374278384480861289623119608055811696590277371424582367285004149795983287836118672011779297297866211175468957898563383545378144820259804082439817558912380757572211985393985794975169878795621745566895741516227339606684715029954779820242968019386664980500181283306547895179448050204925043141748245218864472352239433205197029265621744768053061359175157635479742496015276424131901524550159687706390372708226724477582044821617682511171670929159499423280022008294904454272276182471213481071640818357551918168805950412790282413869914288872733237069750763402946717081542995004200536508234)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3723878398533908688737902826656,295006385145928715806053538,459410555597551108461860008,3763492480676610742045980366001,28558900509164714133691705498047673,102283252980,3773352469772257303686535320821,3773352469772257303688145933558,2436495720376259463445486867752,115169989929,3773381488715303467134850045227,5709671416650001142840271284790201343992960303,93911472059502939130550525956689608825849096082737,30506011840789780536692826153063730,3367345621852282965716307154227,301050571432061101766022453,3763492480381408725488492254519,111947453753,162184964378319173067663356096038966586,3763492480381408776077034001723,301050571450086497807177020,2476177510334501825987165656381,114094019902,302259497341767517918795071,2476107384224474260752938898752,305885979634683029876970818,461828554846790343225611587,30506011840789780320504639868671300,249922448552422044946299815446302037320,37339633152170875229514,372366714822651027402134859,116241765708,29856974740725743914863152077509965,30506011840787714231125196656088398,295005647150034184015811919,5397335743342004957008384139956039195459458384,36749283289818937464147,23041728506159402222755220095014228,305893801864919384413312342,34831632655246777521496,3050424501049698372594478257498,696981373615926283982748220930853237167452,111949288797,2416744296976998214634350712158,3733767407458171298338078070115,285340734711801393967175013,287123632921345234632269049637967238504,189424401348636873194902144500269454702,691534197289090745499707799550777822418292,680645824944624516937202231289189549872509,301057360662648111433389438,23204334447303388507430738125690240,3723878399124258614864468776324,32470161148251430589830,454574999821002989960435080,37192743583977506772363,696981374102783361978372380764608531010957,116241962382,101209576847,29938104371886057809117016161916310,114096772505,2436495720376259463439580763546,23909826915584906827164,302267467254038449236809118,29856974733472189105270564448540063,33649779844097590302113,85080409535713575534448343484636206498,36601258895891119216036,23909718829193849738662,166172485690399667443894345174160053673,34684040540910610683307,2476113429001218344082526770609,4540129834176255411,23909772878986988361140,32321614270791040505270,256314707179050564649096631,15416493386690639906371913330038203,37191554706249824998845,34240472037204135482815,102822352321,3793203037191682791817545258434,3773395996563116707419159270851,3763492480676610709047746139588,37486702611429177890246,470287197922664710911759816,459410703171527897864082890,295012731564574974148908492,680637185043761743939122031412482794526157,252565976928215334293015313978604918223,1911609144309572045044376442320,1911606726310358863196350617041,15659872394787220599591808007345621,2416724951802412891149093475798,422944692818431650386826079716208069802846346904632245098393277911,28558900523671824005096054224491992,51628623005671524557487092855760527890053549212197149620999641,51629113404246428964983335126069433428168075985833920933828058,422945697399953502337621731372336010825118426219184350958330484187,422945697399953502337353953645911641966902030892121700333627282908,422945697399953500875852316315008723763217198175838680677694739933,422945697375418606445231826135392765596125236499817577973517030878,422942885233841153212249627701731168561570822644578458086055253471,51628990873446097569697984684245734719488151014991753335182816,51629137993018020695028387085560341149169778413947482960991713,51628524925955447460556865430387601453146744852876423184422370,51628770125240159304171616338612965710178600317322930448405987,51628377803391831108030970314367500136316096013025353041090020,422944692892006404683719542660476342212490679463851576386993427941,51629113404246429143503635577608498455166145451673933586011622,51628770125240159304133500725509176028862450418074191457064423,422940876193436009812821923998699158705789021695470248130914981352,51628794672112692414793331903947655919271492710963338129348075,391706724409732243803739628,422944692818431650387718142193916111073857295221990240652046538222,3763492480381408751883483223536,30108185147923100734961,32173968282603196323314,34535439789602838222323,31583672463447323907572,30108185147923906336245,36750039967126250624502,31436639013189729228279,340930363831959589640279544,336094070185633119124133369,285340291935918021595534842,233350725623694065024931323,308303240906033340366493180,279289906697023172663088637,1257898213499540007081870235134,1257898213499503969488221246975]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17364184313487025293188892794321445641090408445730494236971936439456243256702687889220324629360727998109345738268319909738476442726421254441098330202363248700873809789152052795690198588486089487094482560209505720814354945236598924251318071985729106867446137096892007353245166773698717464043593581909915274516196889950257164819853236044639294997546346847907814508060000989873709895839928581225958941229655490097077806158175320519054441474118738388884844654012916284791208042061501041713358997968370309231926446162595748481481129953622484935724562863257831624297050105312829560796098076335829363220016536010116478315510032521324979321017752425380489172590127513507108748935420293907005268309612332553110213367912119625817922725989155399797005147021008185419268457447419375126159225525512904994469219964043837778960995291520079988038551649703995046880881975229661184819978254928186978490308997571232367224413094273254701759383353075573261412099939843068602847817247047266271627399561349726687494958623898065542074157373213509802656497196174600773154640525035400236738009913364324229724216342923536008624652775470883871391856034591551602906204936195185793519941881241751489855584606913270211381279228272885677586355904742775351368417610493137520138902906447087849171046981497426688371592441677520081199986638945559227690046214929961652478098737706806129406187158516281215255413651763750587299037998067956796267144453349608564939422039511243569073196099320148385393947516006167684981807466998830239673147633126772629905154952756398662545860373727672505867394541629585718490671645060349963582575683843770956847908393831981188185641487793293516224630075502763345160757711948734274678789113908709931094308250181753281756640258684366752676447017708120817159654151334586894051997274247663713630027391278135381247207695112851929729293943644165159546134482483026982626671889991592676588614667331044969556482950075549185715958194398454176809435467121441024161096189592788977901644236722934362643309547737199756742071187759644019509166630004521819488576497298318430226654432236894285905585984321074055914618796530432986426367924460894408913804737561881715050037346829624290743755455636629764079852430435061524679035478680747087629806791630405017718638807854523057111264799488039697490697570922497869853716191661089034648199977297474241213885840878201816431723625370717505896409279437675836536746422295094090419836380143043448193229986249062057346856188714351541743826977554133101701257702408334593455511030901655565411999316162723939409276615126489323158534311766720697817641016931567386879336873236630819949667855000653709426482613127003134316742644103847168019465307719327844054708604017563042744394063381370225870042789716406015054842386183324994499055067773520789704231855210491030535575662069044815777818093799516080964274155233569644271857441826527693579585987592110428820068393317915969629621642536052297750326553206929202482148644220739809445251141017487435821858718908961134389993154496916657677578585385347828717910614365872280807448298243559634350665535484940238522519742820145503661853481110985648146824664977912160766643504062411612989142039256307410514791465431757403335949313891124574593909983955539982095000733301227914788038657139907723109771216564943736781878343020559657863142536687331451984587247749360322286861273253496112614608125)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3763491271455336935668464653824,3723878398533908715125376587265,3763492480381408787059264886274,3763491271455481050856539723267,3723878398533908730530352502276,84415795567524424396280674722102875654,696981374102595161235098419262847787505159,10385831787687244639828752843970062,493256788495342665231177231,493257378863210619048629776,4120007120223468589941995542033,4090253029095270880087980480019,4209126711137056274081923864085,4209143638755366494641562392087,115167761944,113023030809,475112864947218479671547419,475123491568991181428037149,106579531294,109799183903,51628623005671524557487092855760527890056057969391174120019488,51628623005671524557487092855760527890054877377770456708716065,51628623005671524557487092855760527890052811342434201238935074,51628623005671524557487092855760527898518686280646168019375651,51628623005671524557487092855760527890053991934054918650238500,51628623005671524557487092855760527890054287081960098003064357,51628623005671524557487092855760547712812869764418341453600294,51628623005671524557487092855760527890049859575055272386991655,51628623005671524557487092855760527890053106490339380591760936,422945697252789027237031238774310212372477223420032122406783325739,422941679662461129174934264674390244475325928701236737470232008236,422944492049255832994324582302740956500525330882343069774098372141,422941679662461129174934264674390244475335600107793654503629919790,30255578934535570724400,34682797512225863112241,6302292201365459288327797901464122753925094627489021859380,6302292201365459288324473939028816355830934996210781951543,6302292201365459288327797901444301206186693167540539397690,2505885652097600298778958632508,422940876193385118864040793898425130511587942700413316362235450941,2991065041759606170366187476542,422939670229695221677926976791499670793768006184496740318947219010,305893801810869576514278980,51628524925955447460556865430387601466448175495594316987274824,422939670695591826495179762611972523346918891335529723896490530379,3819512132756706893,2416735833167861145145346496078,1904774467147267803964112144543203138146809012028169299737268281928428098638222930,127827554238124694510099167166950095104674380796913780073046346644825383078046931768219221,2416739461273719756116578145878,51628623005666408811107370561056790244023882836467816913606231,20447046011897116604632826269275737,308312981777792936201655898,232514647329971055917240049314606311436657706452801168457469237099675964151387,85080734133505068915752721102109677150,37192960029468036306528,167502525477800362327216208234809529955,28383135660400473635421153327521089482080682289150322909488468396590143077,295011698492852656843920999,302267467019816075650635371,99064256108,2416739461273719753907621893743,27156778182317086840433,20852813059522141571217234651485810,308312391481982578569746035,2436525944407211570107343935092,264782796933714012697237110,308303831273901288814614135,34978161647371867461240,2416739461273719729718365951609,2416735834053088597730331367034,2436488466673677744489534297725,411048357058066173695497855,166173297343346817027320409715485775488,10385831803403871311258012858881680,277154422952952319775224271699651991188,250569863037254002317148130494045099669,37191446432920582395543,277153449228916991009379161167478527645,31583672470044662273694,10304702164988673919436088834692768,36601637270827585771172,37191933081186291553958,23041728506159402222755218484008615,32173968282603196487336,5174273840196140618334971227265175119138002601,82955900586,61149356139072222536005628373580256940,277153449228916991009307096971806906032,305890702469599640033040051,95841588916,3060328028448395935792596391605,307098446130145141824722614,256315296808249004001760951,3050424501049698372588841572026,22717170333585195676965467746670267,4040787420632753455921579235016,1125473186273193690495435806302118689965776031868655308,2069121502376488532258625379062502541661903,51628598500710840168004705329603594530084199015334299236210385,2436553755900015493231129433810,51628377803391830171367002209265002650545158625669155554498263,45677323562231731524274072920384882694458347558616,696982703249649489134464017534816590239450,37045314008291889780444,29856974723800044570495395249559262,696981374102783328122250460749541778822887,295010370201160965587343080,696981374102783328121069797064632454518506,75529227005228871135702049142757231277619619600500240580482796,232515751690299296517953490306692473666443148120970585765742315962189290575597,85080409585200949090504828480282990326,37487080986365644445432,3464759633764803591346394385637781848090752343652230614435209063864058,422939670229695221677703931225895427512701470778838549145419421440,194660524026999681231361793,232514868293736730234502687084792915863901840881800537301278704980135905761027,6302361055265801686322336205361353037883038327173002204933,34831632655242214119175,2436495720228595419067758450440,277154422952952319775224271699652515597,27009258248725089687311,3464757987657644503543231011166616092579196025099242364744208720762643,422940876193427023038986345546895622986008902289222600822778926868,2357267556533577324573147830037,20447154954256206821151155791468313,303468423089315756156589850,28042438110221288937244,168822178809387606603971444087015479070,696981373615926269470915442552304879703842,10142403264407387126731452154550051,232514868293736730234502687092100691681286114324934662798308971674778857805604,295009779833293012843763495,3763492480381156550297638573864,37192905966481298560810,10385811996363685016678019982038828,85080734113695610434880810926968805167,85080734133492979066594167933251491637,2416720116099134423836301367094,85080734113695610434880810926969329465,259947093583189105867265851,30992789678531565876414268742539068,29856974740725743986936139279144765,31288488311733822854976,2693894148418124077380078540611,28383108700452198933687996394178650114706102712394089185017493489460877126,2287990063768852693607158781768,34481304692310739782954165007095626,29856964820279730287453196325001036,229723062631075845329590093,36602375944750834128719,305895130084535885419648849,3892234614885201898028365322067,102820190036,3793161928547610526922280998741,85080734143402544010713867017989527386,461828407020607583086942043,273244834714925284021344092,3763492480676610735434146158429,3050424501049698372593137063775,4050661917871631396599383660385,3050424501049698372587767830370,18243686561005654557808087485114705637470836583,51628500406019120142865312151498621555183011819336648132269938,3423140386208716660,37193104124837518546806,304672624974996893535737719,3763488853161210035830299432825,232516082974132172197439834659552688879426463885053497729515459758776091318142,1911609144161998110052523808651,455773889440793453876877196,261155133526676654541412238,222466703393909317098968976,422944692891991436348388744917408727106061187718331722963206182801,31288920883831541241747,23204334450932379557535878146889621,34241282748907394602903,658865096222845462188230499495441822291864,696982703330798934589699265315005591984025,32617663014660034664346,67798741600669224645452894423341995932,2227012519653604516969650643044061765900189,20284568800803837126079475362961312,2822654423304230979103673423777,30506011840789780536712617361971107,4288337944261762636880856684452,295009779797257610433042342,24989127097901136677734560738088871,1904761801062277805879386157130637873482701743121897830564999471359768860858685355,301058836456188616423282604,577178715886279451109385750502753301632942,3773352469772257303688146196399,24352620850743750105008,19797493857452180447155474391046067,28485195987994196285364,85080896432393560500852723380489983925,3050435381382074904257051629494,36749337333015270102967,696981374102783336583550101968689448753080,232516745460883521530793433075416378694903623125959186169986612243779739359162,51629113404246428964983335126069433425750076772652072908003259,1911605516794009237832364955581,28558900518836120726619945607927742,305895129976429699126925247,422939670229695221677703931223901504300253999534253762973256816577,51628377713585842489954093166980074950541209846896323726284738,2387032521352242679496432883652,2416735833167915194939288623045,308303093242002159461767110,297423351251352848142473159,3050406367162404153156858976201,28383337896205996949264693000716498517873427543937680636934417770620557259,671437375683057604647930438034640251926948766224063353494144980945,3050387024349290319090063022034,3050387024349290319090063153108,37635789863667294771160,262368634679266714182948825,23041778062448813709110373809428442,23041728506159402168703226862933980,297423794045288006176937950,483583610546485832255608799,10225109599637741990550980380364518357369782053277582628846,238184952586128548187150319,3464771155711644358245379426381012914478374654101749200420001669355505,3377203194720630711663431948274,479174071467806077403963278084087413872628,2476144861367676229619079419893,31288416254140858669046,51628990831541923248567201772367131158846995909570977630427128,302267762492004611255801849,301057360662648111432374266,35049241881443712377145271124760571,256318840042486368486103036,36158356792969037355006,2436499347006054262955282569215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 35613532419998725367183314523995297097684970168856594040581198016992005013560965570199855938240628168372733624137243318268618210426684861458444425044110830013707514465490608985027587097303859514037089450321200973496770505054516751249635835780919676580543614232506550903577518154363695652729187688580396444374008151289755410751753745486953944341073262281328163509748183250426879792348745250428112663957788158141631982681120615401670428178875423513753988823604987873801193946157224253821816656581938795838591360045151174410969572742206556213269388791307180979427619896993238613447474886586722380807642490210772558647754712258133919995878249814706911806742906143702467648023908087330442790346854617729129252575677480791303726295344159947196099622221379773011352163071896343247509667303911537246202567823484635598646794549139995401837056717498036223646447196889385455420631217936734256328221828771777878410657876477242726770878236884675419881209007985815080074338547184570763067818237233190659311450073483566204194221301418386955120483225427711175262590646099566204045079662909833319065402282813871048645903042528668137718755507606112207124187203714040886194709310092911700733111095040708892562896038941500740881687900324084945476740587474852788653633984293189632673438817271929489316594830242633915006931695145011374711277281747632035882767239462436237897223604589298920034767214272532026906779148061109709853368447147810205199680694575081401844630943793218500005315682690199696141333615287494316887004062444987165081071421932421037211096636552998132344648896577487042196017771771815074613725874068331034067036251135957952574363627029197279885537697245243288577570584652709470882736861045516562148949542464794154423336976915128290916078082356249649376626016278442337235139858095830397054714971364662507230245563852323092564470725367667130688148498566270191445133604280646935657763910638838622456880672386997367098565602019580088694423707641915845050764033346658835679461008575005594953484683963709122463007803396635695008546502463672147135813489250667763510550508673902168641822151777942940827022730819064376484660744936191987626600149220250152023049289123125470892373546510460422357449833706281509582019433963781143626023020655351429294053959264652835123298049554670005600046791424835079399036966653663906494193722311969780901598935027919810241650976332911698680833596561400812182253259494659239204163215775711909367134466604473475437149184708629544807805576917560113232610425824234656409835786614837663533974016295094579428898884320320987635235828001338024855969508437140730934041781213459982412200840600213246282730131408063340732538813058198066962951791330465501724932281444989747430467647259605346312458527484423890339444600819164543014258482616689786985024631412023745979354263387654487571381216785124469285784974784111140841512524074065342199248059207653481946903515236149698670091410851930023403504252501230714298603073633755998008773241374961087327268125726911713535746577457378977124382315443677057902176073309758063871239162030698482335906297759077939688469308129467276209062934680713781229586418366258211079256256699108111021039849420578557366842993108241743942065654317008779081433908270878188855432110717177031144349595471244769522400849231631325492613572485707164529315948054656523426983439035407828318001871179506800786954354958879098350345176456143777393326871445588488046665019809394630993277276253329660025102315940258657897908501980532800396453286057702325755152962097090980751690999662027593113647110206211739494242583122644257096300084015671862399647266759903246745639186657055748225603445395170184737471671507794649149269536733131903326219982973501152763000424805277196403052084293401232846214456883351295547780313271808464054064331096309460090961306090602732853767050154756562)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [296215310875440560202356737,295005647204103770776639490,295010370201167567222085635,3464721783543491775842755321973750480513920666787748113639105032001541,3723878398533872664338930374663,67797524626382444011397843746247809033,3367337155682124784364033808395,28383270479881270343482625795997339240540601810702089290789987935447324684,2436545286334863663240038782989,34978125583382422362126,27585225986602111447124855753578512,1911583752734730963988171495441,307088411101201899805120530,28383270468362135791397790941427041237601472084114377225551696703260104727,310725077222146298429937694,162184964348604985494857252019271505951,205376111180557190199366586613709805608,2525695103493445145635467237417,33832128924828120125821589575047210,33832327020619486815331351280916525,31288488470082826967089,232516304018746415702067309314801682029485309946338742320680794805941499762738,2436499348039234091454317664307,19797899940475415060339222150617144,10385851600772502340019491095222332,422942885233841151018614492833301238614425040104245012896100554814,2268149173217337386396398393423,2268149173217337386396398688336,28383378339416203124631350236313636114080667842269903364556269333832440041,243021246520722781740603627,2047364698541441415172483304642159219185901,164175317381546085392101686828750543090,1822468997524277513199124158709,1822468997524277513190264510711,2297850062753755709945628727545,1911609144309572031850236909820,3763488852275532122114085492992,24339961177119318538453712347699457,124233214974728020690721626303670756335737672767770,31560548568029630741587867428133147,232516635356497535996980021135881307046548830963875056827287599513531986647362,249922448552426884191353136115234937158,1125472090146976587334541048940471128627731409701837130,1260164081043365354423320582969061690717506918068459861,1725635716052277872317190557748895400794567013075860139967214126307672,77466366885723369278095657106457959172635198101893,92085665475806835748377663921159138877670012361097,3138913080782296884302281876512461060319730860338083731892,4209140012420629508509377403319,1904776274189523598083511438868859273997388373624538398788073941196954522622925311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 53759688681018654639073434548495384270953836648565664281773470699573813117981445902460006198546863470493894108665728251378197247630552358535208805863441810010890206796324705834788563947841589183708418924730715854211209279794340853902714123932100935263041466966368935128052581782426777605068708469431984786263094445818621272291965325789592957249232196180765388244157348121070643566508442399176719141309107173764546324948270660121579167517095073827376304847156163481098341722787308072205365627744148412980715865547257522374908561398183817664589337047376875650758079619408503721046955960459918353092953923995178694668933361545885257522861397303924114571821528342450056394213627892445426227646996119005081567993041039840294072699817818567573305174963750635875781637317083383368887848299300543404745604428286843904134324461102478736805893679027184605298023610089769685894325073982543740715020418506980980197640694373951774479294378752108817623415029417769033821097121400939158091664798845090338019384542756845664901827583575683420307440248557158852292645569472001280936315587675965827810631586014578224302411879452498565936618341136652498828222726658493484332352063510563759439438155002962410666278000965134068081872085149635799378002109561512097246722929949150981413570190607462748116596129537469477294182975152978251259945645257210355752002189522730077494909217397363044279562185090366612833782071668427370747866627278019968848511238944889181485045854427399510551338109148390379612093550458268556769920507385652242687245522533519107659121684288785425104752641446335272500708615834983175502735733781162150626022076665712639299850323182135925761975302537113530360595510515852969900449677225893421136776072376952338624444833075386644450335879242162202575360036124215989321164863385986453929812165256339474919425628138606837759987103553654349819920093280645378611310556270782446710002163126123628996063923949956547369057433629170581983721380996128981611832523305865803689924870668325965242596357029979461948821818176226937990929786801733077320951631418092789357429632832189345408782055370810496353005086881826858849594607189037775832180839967188484941911517918755152025297234457223630678986404323217443284920875777809317992402769526529892675652738974070539249906977569680525773211838766373921157350353972683003843187444247928469053851361414968001987974068527640585616666614503371753342884404353718609385313403720981983915905547203219540570235328526650812431492819395914452149990253484692961042251614516867691549026246565597557949403594493721413418410673819960782968165268585756879864787000972231215470504620735451495395373822953440154473417609271865181587556234677852511649182500258645889209009924398455175600325302740596491810847196377490844386322292010124809583951622218413773164369010711578840348600009231344173960256680945101352759532672425185524309986442843393039053614504131701234735401048221130011318767856683722332455548)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28383378339416203124631350236313636114080667842269903364556271532855695989,3723878398533818590357076351607,20284826335851861729320266833140351,362693684952237913229597313,422945697399953500875852316315008723733506637232989554080115759746,1911606725867474862646596967044,28383000857370302930560439464995539954804489350385144540709789870597773958,32616690140372225661576,5709682301696517132684382637595283649372756622,37192960029470452226704,35422018535405181606546,3050406367162404153155515980435,51628770170142969743429765124341971484243993797879154460760732,39881383658228796870685496806610442910,680645826161727554313344410589044968659616,4594082886394813089,51628598503703995655062865697268479916703965032673842619128483,33649113238778796219044,37340443892473248225957,6302319151091257607981123607256120018826820073051158649511,422939670229695221677703931223900774083990666502703289876245551784,47815762257045511871145,276876482798848542256011947,422944291231055125896776658403048811786992659264622497758000356012,297430878387744801109088941,459410555597586292834474670,372357417537512892522470064,297424236767143568129858225,513811036672437910421019315,279289021235282238562310836,233347625940143951204358837,264782796915679820830972598,454574999820965605759785655,2971186666095715317053902723768,1881896165367509754192568359609,2486073775323033812326495165114,1238086335987229865071686884027,3050430545678742395942117087932,3723869935610413561351290264253,422939670401352683745233812000820396812810564714513423077882632897,2268167311384726566704895466178,10142403270453049909069244167625412,33832327020622881016240913838643909,33832128924828120053757393903426246,20608176124192823071773857920719559,3464734948785668815147460497336261000330334803759043711630390865599176,10385831800987052239343518724790985,20040932297552012376965537136319178,25070296340730316931745904729922251,10142205168611741242949953351457484,80427868161551126159978609706995718861,84415795567515960144007297550290393806,85080734143368688774363780433075673807,85080734004719403193737504735049456336,70456386216586847059251190246918003409,249922448552422045979533735536020298450,15603949491956813944850474899610249321758659248017923284556145049115187638885303098068,15165187374844729088185377777553111263779953365,1248182324174529051580930222212465619796093981994130134,305890702577699229794441954,696982703574217560389443564147258583030510,276871612173775768615230192,19797493857452180447151076344535800,28383068265470721042672761021786200530551206253521525841789804582962371333,422945496459108248794452606538044967516544017162181962878414134023,20527710128039652467144670825454345,295012731564574972803455754,3783299521305122785448399149835,372373504827760416759913229,422945697399953503433747959370513199477882050756396615700279892750,430393531643407235837729552,297424236695074984881855251,3733781915305984529824146791188,2416740668871193653455987448599,51629113449144123702534037394076053153501124395442523587648282,3464721783342624520310747537437435395191019108269696976552144642939677,308304569071606643158719262,268410017024282097609382692,1238086333625308026694462642991,3783299521305050719057461844785,1911606725719918924455430036275,3763488851832612035582506212149,61151628056158386069895997406646704950,696981374102545613409348063619647491840824,3763492480381246611295070231353,3763488851832612105955277445946,2387025266911683102404143881019,24502408684908899866776931010026301,28383337879748340028152963172532770340383028492461672402304344476112821054,3367308141019678070733075487553,631635859755516942799583328910709858900802,37634727007558166059843,37488251812312496773957,32322569069099636366150,307103760629918017554520904,275666374730075200696228682,24502408684908899884795727566805835,308312981777786339131890508,1904778085208317745599057960733353343052348869330602897034483803620714048493361997,30993245275525609444835444854233934,422944692891991427579111290202231960199311126116604112486010362703,28383337896203586493140484256345717312891648933445949094254292571834981201,225993748123297664182642430146966756179,696973397761173743999870707913754303011669,3793203037191682791815397776317,51628990816576145545634787784858881129450453297712597680167871,280497946928776278099270592,3464772798604976382410765439211260451870245273506797735027315297393603,85080734143383198392956350007671036868,10304702135967960400221123665075142,279811905220486822755186775288039218120,696982703574088823093889658419789171923915,2476107384224474260752938998734,2525699947904541684425098730447,3464772798604608565522025417154691418030438643551574921839654066363350,1911609144309427916661892881368,2525699947904559663630645042137,151133585647605209121987546,3763488853161210035821708483547,10385851615280202705440965206055905,4278471909355921905637561998307,460616676341022876380797925,696978715322085007520746944433366606650343,128285918086609307134316868023120927727,1047162827298978632456915487217115497883151934455700788654750241117780507085798944647961484287]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 26885457783254103770578472080373148833163062749576303168806697774535381484215802346531032285872397967034490458232220052556939083862741088736797191096464505469717804139813345658628149196465279740877361584421500547089478180436849495844454641012050196694747714632444303292823170915986045056330558020877386061262891247286673453377468668042090629468959114010839242343513406263233378526634437675591034022577325927912265045345510706387926759335613581393889934698489946779155652540567068950568417327653481362152301240049912919399634823181811067517877411257511186844075649825690665897710546969390890082381884143520618818249651413732610051855134595192182175555187200615968720673187135171011161150568678161347578991557207957489638312870426040871790323034461434828266434772283619639637030052320434918559110223085267741886750338630526472663539391979937842041089545947681919919316541195952306844359693604796008116331926503909608917784051162977079856209115268764742608008604470266654540739874650910102386072325573676512974898368474315605615850365352798168841113322544374764881201488032368274186512890490201520205462802384888047694115006648003055422364282650860308908538070248997492906222160022362165225479304125415997602495942003478538599171866471100355924351890155744598073115471881759487507507208821110006427268005315865996197384986754633269856364585890136502484560703879650454070889543581399667758823392633037614862575963173737495578453631732729884342706759613948748113012645077762066292090065903315078894465113355903008878558727911256890993557413480128271246065109994863779637400369631831279775145579105866796320836065518511302908280680828418558871806525462588268110357166790740678223226465127358159762408520819753599274642698846470070158647634968533385241727929949013794446186117103986577419468072931899439261866137093397466726024200618377984223379423333554623582905144616599369740878498736770368139093193118444448809015696573915847120589685215288710941444702473623858370436169904730012047657610532331191881582110331002626964465539168885118429769684759100864526104309935416768793087741344801291207746969672654207626513060309655922247400826769521536168721229276485148598074243773410906238769299392584419820530907821573352649671864339050510562760754120018828655277007596369425521638463670278020722342017630548297483033919933687906660303440121600207948634200271418638034582085714546803472303115929094956031994352956373094753200662641251863421149470835799629052854075580789863016071318790483699668692430819147858162499927235060746191375834455189029300614625069164000144409839772175601000088366515558389864460386720825139213888370814475031725759017244027275534754329915702453877545549583506828356295550653738447160130591805906067718749194136151250835841153133252900813229308203722628022176243274827378789011057192713662777152268479770814631576237290634318119278065759637711790046659605302708448088530862051668239906037405191066959858720715674460098607804777558142768123329604386972018874624509773596704579924226600361157942749185877054566585425494116930902323624972160794000138146685087693520799286879968851668144263789549310071252673650299749728339866015617446165413648354793416886404185221661505977922488142802283020944024020161905330159299708440808887078713188499840373831847269862969362002166237167626132823560678028937704293610895707865597)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [162184639830051325739460424228714716381,28383000857370302930560439464995539955469346756999886925772865166139366624,469075615591746287521897770,28558900518836120726630940724337964,3367314186239072009213235207469,302259202175839142352952622,3486193907448908450652113345840,19797969280835569518415182232165681,29856974723799454220641849069542713,3723878398533872686337485446459,3050387024349236269293706845501,2773169452988929417928004312385,28383337879747938171012323236784829956701640013491069506743460590752537923,34683914569881133915460,295010370147117773816503622,187009140609790470055234848488889310080328629798545564635687127778241978932371369895271751,232513542888777787668698032901417416746012998879495163559917737878171242601802,3464771155711570783492544748211915668920454573264477440917030607166796,4120007120223468589942800850253,30505942506474107692912768907484494,297424236767143569740569935,233349692191672781339008338,15603942083073900209551620974988323688797249668731981588818847796499625549212618759512,2436499347153718307328715693401,232513542632648420499610687558447521186087078416137845990768095230620594216282,646734919404947560409392842834214555485991150122037058866031762779,640152901175662736240772966103985153466060206659502739412637326684,659898955863517208746632596294673359525853037047105697772820634973,671417487764765651041717380572574813149917070312771807918507335006,651671433076911178535857750381886607090124239925168849558324026719,673062992322086857083872349755132163565714923972174336679609507168,653316937634232384578012719564443957505922093584571378319426198881,370025925411830668109386897496212718503281535208750201647167965241933329276261,5298052459765330414873746168497893615207813375378179481572858793991526,232513542632648420499610687558447699592051325117154162189517216200429974723943,673062992322086857083872349755132163605382199146159370045747305832,370025925411830668109386897496212718503281535533635190393369309037724503842154,25317308752757778611279970784046459553546669722622644457673900128311301337742473043307,232513542632648420499610687558447699619278567742469212878286326411271384276332,232513542632648420499610687558447521186086414207847589698522112551470344838509,232513542632648420499610687562832516779819004658885911729276816958841564634478,84415795567524424396280674721834376559,28558900526089675608294316799991153,28383135660394647724830061185614214129867752706859004263640520487265115506,411048357058066157857316212,227304768017763045266857333,3464721778521663255987404670922628930654298988664521235073549575396729,33102090922442304257551995165154682,308312980876996044913450383,5513732033102535533231082289194042683930336664435230595436995221331352,5709682301696517112872505862614483629014392218,297423351251339651318586779,233349840089919732853710236,37486108081297682374045,3723877189608089100496201883038,232513542632648420499610687558447298107849714163564764605255992064564734860704,10304583293723303614053386203897251,297429254335577019732663716,422944693161710642771641555531869841219052518555074554144820207018,85080896283817785163665322033730821547,2466273990020326920764349259180,24502804842653959204874356727815597,32616690140372225727918,31732093114755835895215,411052931922660649335397808,85080409377196797426483078911920741817,5709649632595450639765904421608069172983700922,4040782583748739252703300099518,10385792160306032874743317551553984,3367314185206000234111855009217,232514205618186760168425356624917301193789755872996995706368542099138512592323,653316937634232384578012719564443957505922093584571402512708607429,1822468996195931855299094814150,3464749758326684706001839847419297341624775586331815712435739024596424,29856974723800339790458168908750281,2047364698541441400664340361511087087984074,232513542632648420499610687562832873613524905578887921963917730560301366189516,28383000809649465417580722897405532026974676866400246450942308410631560655,301057360662522765765615056,28383337879747938171012315929009012572428196879365572476476765947800493522,232513542632648420499610687558447298107834425850766347441092508462803421634004,28558900509164714133685108428283349,671417487764765651041717380572575786873957236553125086013223771606,28383337896201979138164641930695496135723550853024203921651949488079019482,37635645818847963880923,3464741531808479639785799162049374745374468504130154205085396930829789,3763492480381408787072150281694,232513542632653357817094991236148657548200587734990660400999316955699309092326,475120244689819433395428839,422945898267164122398842122088375784506906637772671078105391472109,232516303830007039963506874890732982090480802773608233872900667969629289094652,422944692671219279686041492048313962180886973979111886501625372159]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5172927777650441547639729443508852151028909553134889941575758567065304010610609506326684759352411792919132505997704777450372831551740720277598887156614083925499260684958614869910375540911837307880675956574154669889837656119526842407660425691219937336134972360663168804870899688314392672356121356594433125551205244563093748777662413404543124300655305771302559573932239416151963322976833869406446974750398380185536175462196426121262844355223323971575123462077774145933711569359419772864460120509763680272835597016647208864970322003382972080138631359962617513021342300821657901867254589224884266643661913114548950721102426112279704990760381430361605153059394221257336909413246076558780949565651296622599872357816697069135195987940042942609001719368419002149300281043651053615059962959489341381406120730560820923276989497589802415321446303711933098730697546937099412184192817495120408501125424371516314071994162901421566352697757130313433169354320801960904034563148961081947347583205373709532869178991895445317262486357154485244968973407675588081286928467818362162717078022414219300672190030492869770259789546964468940646601289255210875285584097414980219057398442922937936537896241354511570409116759537553194695276805478058415107559238246083688712001683371535516749386288719445790062020828644685688208090617320121449372944672468498374911937963624539206780721233649868531204166018119797843320812109264620946938600008584239413785595562619042396696958572592379333032811619596677179808734541865819993451189795166763916693396360006126649275048306023965465659384089213359700443739887573985633049127568769560694372446626373770170796280367154388160089438447651939956737414968445283030319313611798530457031789888895485739761525457576340030932814168848790064565801205928232830123322849388634808070928283814474256079064216968864072624113148930175677941656093574573569271873648674667039419807474928464347656657112491475413761729688805207610977926767344544299785118345430459380361575372364068217408984887837324742492469869939720855182636866563411016131973008905533517635987739988886565156033886349625700731442042755775570647409402491400534805443937597572740221416474245443200441704565111260041886469296945176914078209877757437431357397388683079735258444753050458589911917280625705042816356239404595178107772480348432933306103205826757570889802375369021364880355204078139903528079897796263379689187874874217904109760587486975995049413039131503952018595188018872723437878005393631139988264091727292745055581731642901985188172575506656276411227720841037615109743810925871306790331613619075194642544530245637668994723499855084483060540992692424770326586839916564915181489133134777392421691676944759195875408008469154637590441039325536446023094095631664985107174247309695646212450867568363035897378078567210533634225260862376897287626838311959912765503856696201745323583378326715498669297971454859644720328802525428043672316410203167419648591379364812980707605867757279967290109853846029110216695430298116344223049073715780187908619869191881872417952575794014540230022381454622884536672493364947295870108368651639772184734039827407303765225627201586986213928134695875095243253418387594613248883756480595805)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [502931884887518183662231042,30830530399284500387288126004829699,23041619587989897652028568477507076,2307781390870665064049204207109,85080734143368687593267697176254225930,422939670229695221677703947561442881622301870777513244251552914957,1257898209957026416042617642510,252573928583552974767834476055115996691,20122586818915908034979266218958375,302259054529800367040470571,10304702164988674387810456792112684,297422760919513692418055726,162183666145628870042725544627421126196,2456294297195670428757219089973,15603764202901139814019304449329284086926492455750152894768190178398029413788404850233,295009337021345646195940922,233350430385732287898361405,15603719710692604811123185684674214531931121074502435698822132205382662929998753766974,35126762546024131370559,37340155633507915406912,27747164064665387048513,28485069849815329578562,36750166096499361029699,221258367852090647583956548,454574852247034997724978757,3464762924773918233766151846802857980032738876875532299669161668681286,422941277927938087786555231042072061214627776087149129502618459719,1257883702847082958498436783688,2446402867910741228296811519561,422945898267209031056001629639017718011933070209144656669814726218,3723869934872273547237672099403,422939670229695221678149984239495345599648173557768291921508965964,3644649025912980940604503006797,28383081740505330915792669353379082229547916826763554478273321816974335566,10304662521891426120934952484347471,10385831804610435641393031767039568,10385851615280202633383372511419985,10385831787685473950608843332296274,45169180348123860853196642760768154112175293729073540759971748195636289107,10385831774387289934847916773252693,85080734143377149040987331453011140182,71786750255154611560057517348058439255,84415795567515961472821514555293179480,249922448552422045979533720134267870809,658861771611115532760543810088627452714587,22828642209828905192796287336043525973016883885548698734195905930224873064879999884892,422944692671279144985671330276257499919045774593391927854292704862,28383135660399669823087096873278369391078303535446581203056661090782322272,232516856239322479814070135650165525879301303755264523928038698242426258497122,28383230020207982825641106584710578851351243563009777550207874679184989797,2268149173217337386396398952041,307090182457185464495021675,31288488529444641349229,29856974723800339790458168640314990,29856974740725743986920746115440239,4468072241212071539,308312391463996776758845044,37488251812315718524534,301051014171944261736046200,422944692671279144985671330276256769653261206866999111383994769018,3464738239794538258274102569713031269451780191499142243357299895082620,22717259503954093552173531802115710,3723878398533872721526152502912,276868955662447781113241220,1911609144309572031849968475781,51628696565457486120152294056417850927653683463896206266506893,28383068260532198207728304393656019585260092256654485636012141290049674897,28383324388255067597976688241149248308870548936744120612486364354175213207,232513542632648420700821281975546118364976552889580543997566564238739239247519,180784176036588914836150370941794524833,422945697399953503433480181644088830619665655429333965075576692386,34978125583383227965095,304684285605361614123310760,1990845768713845480738013847209,295005647204103772118818476,10884026937243897532080031589239174628882161328,164843095772086630362388716330688978609,259947093583189105867464373,251482546468226288100482746,222469359995307095705198274,2297839181240535336194228264643,15603949482005820848045797102123519266843702224828657660703103319842431059524196933325,5709682307680071572579706540964966712135360208,28383108708681730981345598063589634824971366391456924746443221569740644055,232515751676822616403130754278734598036538824181079185083662296748658150252281,33797804220431612354298,2456349906897856935171211403026,3464761277863167431392542396629194368039497932828158453733374584856346,3464754695844938209427925019844178866776132801957720787848566813400862,696982703573979861394791169946106867523393,166172485660683059953377648982088294210,15603845727770625298960485049767110924483088532839669272028235187167321863360217522027,422942282264152891200628179103181364747333080808434395315986407411,1904778083441201020463503870038854315461454426723052672652575773690806189700849653,252573928227026243896456886648697659385,15416493386689754300513593473179644,275658111003032741124415486,307090182313070274271420415]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 429780467818841604409370749566593083927998256197658647178551236509030210711230231398356067119315952268626489546482964018114004630743471250942850433416683201404207746017641697404194352207020186214682139317323435161269548087067698935731085888579899335730338627071129952585719987748569658753634897743736655916243045253066370606949048522782573390642621619070008985288138590888545960582231713914166258200497442949606071664772415620419499576520487976105262567377541447802802192967468569820311340115825433960960033658764950550598860212748881729959198920506092748856175969272041909615995427023067251569444069563417949688272144652828370936562507417330923722223084331070527227065319411632636384294037285689311134319899090995545469118460644429778514972320957056010562809057971396950120142144024527756172274728269303761424415291453247188381487618088957672899274354306372218734915184709115855441359687081657970499347368609209003366750360625422914164434757902998260298734432465634369365522182037719675932413617585969824013006666112789829996977821593433254347592708404471611680428116427440421398534366084333960283382192403174181873721911012808376128185590966384347940125994044275512393345584686837214608540284479460172421758163472986679561134922151349388022838178136269714445019283666017318712327514546046213413639755471247374060001189615825700027895239818046293602582211921277193020362684562065061311603211330646641440470959603257668294464589050768706116863299866848333908276247775662473537379680994966201608065384904994314587780040186010244711910331198341627557013763700592999968255842887505390680264556065725580070419647344909096604386165787775572385863200502625985227632649386974903283127384705881305150346956449197567720781193056024907319288517369023046132181553107078036251507008370177914261015117983676184927842416413316467262699994292374868233979203354273544779994883748837672989270970336138562987471392790405762280387386418604660240608088541790021870334237844683604698154970261471282311122080410434468913610748541950211177252701691896563367366003058900027701943985193700068338312892488540643645938600805404209897047992835429425431225398402324789664026881000085403422204815795813016239053625140990366137648083763226361367977420997047162435878046597328736230800825568233638589836211525504863305390586072691500425500432347120127508984158586737470867362110839592610781311946000196904263014363749559210135997040500494589126799712395132153494998078203027910680764494635787359585204006341195749912003113990282161934007249118842313337001721787295155888177674341805601790633248766926185746187423395950653312332897998215030568358726823685028433794775128757130257636059269409334843064325436088974433118718625619836857586525770086782115030988744358315625492356548011419334563991113182615120667377849445524493361777127285169888557573447903599533033439791958233810458804248968885830508893371257968048762582121895793858232553442938929967027055653300911614462027503143556754720712743526094660916331463057447601180181986605053498367199724099636674095725409579154791172961047533292718644950368036285339355602671273072154914308887960901383474338839589247973748471320303328322962922709461829399280054816275743291285588316265649238908745385344615666830179325562485344291343085908924724534)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [80427868161551126159978603109925953536,85080734054267234994841383487504130049,2109692848188682590625582424067,24340010752750362258767647353643013,1852180768130816098759598710792,1851340784626054464984206805778353072545832,83085918475215905487503445102160289837,696981373615975810048128034555024592478255,257528946796050267701944375,1911609144309572045044108009638,299847252864026972618662179,232514868253286934193154209044720708040071087772618995388681540629136319881519,51628377713585842489954091173137873276268848088827417482142105,307103759260823715799802268,299839283870492571018404253,19797929666752245684287226529292704,1904750941246655860732810752478803555058084455359726896658944510517016449219961249,2416739461273719729719708131746,307104349142298525774684587,3464721778521663255983750604586195141539440455233965395753570520277486,51628990804592197227299986822060531783737215792604071637459442,3783299521305122776650426032630,5665004580074222169701528745308410700882289144,3464767862090936527072822645343448720802808752212569878167937877451260,15603942080357814073882764259702575633939815636490570407255980003318611786826536886783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 18698278697483114031741283227224013826923673131973185502369610679110106597099693506573209988460792135634805571121397333629434480401867444980532311575401012964247301578977972750597577004830600433238155581386260094695584245259411690548996332695721455390979967391800052005405255689229892711137093923435259274328005746081185641890315426842965640293286051371367008524589662364656705752806095676361148167630147241175283264401734429682164720098919989087977904971289113174396745422773879977102023341907244011818749863635506170880118461612851630061935544704702070844114185837016931035263959355012132467448695836183423681806235157600873783271202617190811184953888565187760249549974389562038761561791619188947914476916641909272328721507984054208643718157068952203619466423051536168311288398873646739176222846671599810427806497101867437312514330225571892177048158395186144495554708044401175455007844576913538870082701479960477125769833047457464376135281373743548438479205723596453527326095578307085426992978766442734519029118562552192945061748810180475805293072353670357806104742392594619983379624827409388184915942252218781379099287135944826846349841987633908141309551534826024363293182511429782551853414924437238879557767445083856318755198811073771545604528490319370317398133737852741501542213456722744162130011549650900005553871702910191356836131858175017127167600421532418829224438804316640483824620066574125000484903952561499987925351482018501935245039781878875421063926979878451276298828216353834787034767329624807718617451831520674769689821843802700206515884845924848509743125254484706686782646605826705135357903218094709750489392501789581892752889429347557579971832163333575079035871546353004691318755859519171683349034347496963129691616479061391214550344546911874517330394807992812729016199706443313125127264718863508673210600973121252732609667320838148505973932629343018526986621594685719192277611643096160128873117508619932998128508426859430565629278315385174671256269176608695052385225337442934569916917294082552942688564598755340302553516543072562034249614626300175586671231212837206070635272846376857773233464247127477624341985448204082450348993838339386623464142776897936775399517219677440111565236632713375725263706363030953617962530732450486810810598417068352818787769644050215535797999583640767458975045460817033286109047354114511824346723605033063664852389349327264076454363795592557707481427908932337617810402058006305759498440430241577383801035725904644316203202036062793913141134781455406129135287929802888142124496349532454083485137364715307829678804896518144293544706396571780051430030035961053555031678910707410312521469149949600240969351327179544106795894736962989661023964663610587968015091056490335268050233640646926316963428196392145087980449210904779096726562284159276590150795350912416305704980176253542336333916710140409968995567042500665230710686655516339052826924930237363934211073665846)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [422945697718667662525117944057034000145647222218461370997894717958,691534197289249229637114900060025834218090,232514647329994095190729497585896402089835057678887314599429400260891832132209,6302292201365459288324474020158417286947815939491304481394,422939670229695221677703931223900774113698806789719760876299887219,37634672962157171810933,19797741476890780271250157168894582,2139382854588531024339027534455,2297893587181972508024955380347,2069085620035798989999774815437126276391548,3464754695844938206433673272731761753605160885239305080081401299509894,37488323869906534703751,23041728506160583048569716004266632,280497946928776286155481737,232516855888783927142219861311265637646250654769524232034979298073030623142557,297423793991242609478181534,15603838317076472291136099436430165785733620737269484679339605674830488681043992158881,422945898120044559610815681519571755017802542827477017766827303586,696981374102832860234769138515367879942826,168167626293144642125332160143993217707,92966734038907238826685466423960251671418557740644043179094665501904484084676369802393856600547926705,299844891680778949317239474,2476177509301538271429877998260,20284846164661863190820631143326389,33832327020621847998572786104050362,85080896313541645766305691673683796668,232513542632648420499610687558447298140518150940330732093456300734855233282749,2971186667128732985183248458431,3464771149885414948212880157088373776551411835696469726751072691069640,28383391822678336274806757919981146797630891602232088423466164175284642506,2139393737577238715814478750414,279289906697023172663288528,279290349526967332749222609,2287946543324916370087401497303,2495990595001978371718526411481,259947536305046874896704218,1904778085208385145465725837332840010590066418407286989895540155051916807518986971,232516856104524391580379560185089999919232806481821863639346719532814601462492,2268149173217463502580470620894,3464772798604608490691314664147974426680569273119310435227890064204517,422945897874752474294302045495922958886060023708751908539410588390,28383418739838670494967491950191871700323796073189111812017257203602203367,226096285172231957805474536,1911609144309554017451727430377,696981373615926283982157780998709385896682,84415795567515961472821444180106322667,85080409565408418376039506800398017262,23071097846121779373029342954281810724206784542821583155826988291182657933269576852212,33832327020622881016240913838121717,4120010747443595235205391852279,19960000754931576289883107172819707,85080734143383199721572292067951682300,3464772798604608490691314664147974426680569273119162861275300387791621,2292222449743672630152914331697530260071176,304682955638128525574447881,2525623776427347999349089084171,6302292203923354784383314114995051506495072653474889376528,34156647478486546852604745595626259,51628966284663543373078253088508097387255120515885696638428070,28383000809649465393018883856643779140186537699394933816238718601206866860,274454203418564650863272877,3464772800211938979536273485979411434675067757620456710872069200847844,3464772800211938973549962779472033081712774682814561462361369504818156,3464772798604731183128246160295607113010791344866694587848526264706042,1047163324440089842647738900443084226490924002335472852421548683032418643628489376132326925311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1874089768109593636347144667023659837159455050153925974158349353142584771051427818651489037028792242612844703173589080933607415652065207725204204981104031457060991219339210547973723409283152730042287459415824889906096968737335010358352064488441322775689631884616457630973612116319306909596161773341793701515517022151656927433811951897973733774516227002902006757694207109460292671027277257817066946621539462005557121666721809372411644650764584670341164249960949955570336899006427698691767725345718173968804937341704528838110757690385297277834428036734207678067282842353236395304403292629647249311611914528674456688044033148570654642901077454238845768113259900161628302398812666938389993640076393027494959265962439745659900995462481936691755401599045300245741881944094583803978858597355516810533182180311329859783162701218403501731661854644978302749668253992622876502490811067669787649939832913227681120929146545988674556379698475078524967900022500759506890076059576056691996902807226204139981422185262094571865973983312873245875823464040365587267282631723577679566334596883631112977925048550784585871066735250499421579762501026443262057107394089228490558416927385061662307522817416660260746914682969460230965970208220015862479011957779175670033015123989382601574579084874827498418504512169342518905996343390457675410256350198830249446394249998105885542874218831382680245966814036427446242891122735165824524819607412887633573369389132086444709589996859450364275136647546962095075668148066283122543024366070297064051637616973777632590405573327545053303502475331920927275831054503639890457833178215435423828330854938141793314049061201555394715133936495026517057961013643496879737957713342156044866344636649554688742292746611437243499996495761868576548144816627353665095801741275702772130082230949579486774454390191122827131419000888556861733269197009045855209449248202839531893832197905350096336112722623005418096514633828214885756492581178186449130452989604332734532707620983068131546641544140171883891995705875954917139291671584181058310510367981495921595520146760132127913637874788730091113310282799922972441061658010534505036154652101033680893641166717866647924003874539844814123049837741519132105169734375436940004793345952731558448109053548641508645961320127171505450489497429288210328732118499563952766088870525504593942499430535445943094961402901159244649463347569911670352767539413870876376509741229224383089131717298882454755124129742546234112794868776090614837270479390885786128675248434539035363644773474513910769945306581767668465413534033295775674804183233465015071532032950986815934016799405441838473520759490512834483057381444333209700619671900122588952630670832006008716359989807862558847565119292488397817526315524811032510660011990412816269056991849395485829741016902670709517821499241252928695945452041612359364348364073983724759977435419351786455242510819509213562168630603713632117774069692324763664204403923646147111945342863676432145149275300952470000728591136273551572262358856643378082197206178219757)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [422945898267179099502469087300075362637697365729338989708827862034,37488323869908682712085,3464748113826708897664261826825524094934694434300059323240138333922341,281709381649680333206660134,33502710378242754946087,236623192436021264718125644604373083178,696981374102832860234769138482382531109935,126291913823769722112944677404126487731,1911606726310358865399400899859,769322778486994542031796115276322182744752435803432257,459410260233473144847770946,6302292201365459288324473776422878832128242679720256644584,6228621665367269070417121626452511970913003491039800370677,3654553757219497260254886766077,6302379014197608965354848847171198073432881314821347649023]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1199580438735356634347436983931589010893287949003484241216518480604702458767074242567568668996755305051152606289442178020587159594918221183769669915799653112094428658126995307159640999507330208769668687682387602479327435516035318069815413459755407295557498253102314575018632243184624912141592534918538538296305679250202010578516279075873519425609174141656886672222207597942495550700855328360110860989034110278732323707218343975344380375515751465097718513623198245057672803048553113156459160964992603220090745982916115940014939666690831000725013595898354623566658377459154227773763118210496997941940506856073134896252557618977602353189409188196473343387973274885178719105625319122333147606276674208981885122035494638876518436407903782828504144946674232659651800953708699357557794142236548168019734535561955747687961280103187719800369040329239311650358447303715418193306321722594628593125368162373805468092296356791566823744751821652663488048242274080319522355584277977941316619790823258798608516953171184033459002513577430295135141813976812001915103154437407985724183385261631420965509542362653637801758877342158926734357930640601606100750444757622839644318510683964633395508514112270359812333958201731018162653827348960058634440046684315007953149640108432266032020941113957517854598045743292082400296461468062807698982174444161182674509810645899597429209720199365723723793529530820806374765360158917404506914312655888035622059967574570453388799624540604565998802137718028169476253183431424862661300157029204583632565080961208354868009483617272415659124552027052880306652579822551245182991659751755853177084263923442825353352490545758185703398934512991626346025332026101935947601763884422072455440834174968654883507857401374688069567912511328013633223134578477742678929040470932002820479302802396341476100541994532633174768660173493890892717302107429938369738101378475726078247920901898922303230459883432575303742372020317123008442895542706920523100216847188244024471581267543959692052923639486857172310115322486433744040286258653540427688210531420715277826104408349332764827331647431940487450228354409959098462936521897318332108171519245561083648805959309315669987896888563431731990498755308605494956716910260116885888200394702675133277774713098135647520216786532052526199779962291621438701411241884730309249091230683753148429830926063732369120858869768664307234100858459754060746053061532196259150103957941348456841500258404166502167794770370663860682612182203922871653490352353879749098167512460339730169239595784283073417265947078004909531131027925663565772324055949805291167106733339390254831433604033920400319668042074729468414243237792405588105231035692709705119950383256225315763677403737500765114477758554865901653820604452276178295880187803290283372290313061093952757878149570726898048797196670897284626459996659561352678584493123538282149239864237413906717067188292394475026760173914980)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769322778486994542031796115276322183123065801767560725,30107896884559181424150,304684728561435147316405783,34535439787401395217944,275661653156333624854226457,166172485690399667443894345171471869467,646734919404947560409392842834214555485997195931924946300514215456,659898955863517208746632596294673359525859082856993585207303087649,673062992322086857083872349755132163565720969782062224114091959842,653316937634232384578012719564443957505928139394459265753908651555,45169180348123860853196642760768154112175293729073541055173714168072939048,25317308752757778611279970784046459553546669722622644619962897191497420286838163252777,3464767863698266982987225370643754408213595107865223137494575485462059,2519868375346633060837404244476611707403923792969212227303681330018238648591754797,35422018535405177447983,653316937634232384578012719564443957505928139394459265756861998640,34978161645170424456753,34977837320018503050802,19797741476888418943878138688874035,15416493386689754300491601089570356,36602159508052907959864,2786699488504505028417515543950625729128037582355915853007918336210326926220109377,3464731657776529652806722333176157498724110937138634272084862988363332,3763492480381300654498920670789,15659694097567212688447393966237259,2466273990020272877568820815436,1904778085208263815826469357036257279338355150699084736661018953391358626101634644,671417487764765651041717380572574813110302988465235702789554218582,645089414847626354367237873651657205030579214615098424975976474199,653316937634232384578012719564443957555492893943266324292719519320,640152901175662736240772966103985153515631007018197685385930647129,671417487764765651041717380572574813149917070312735739539069773402,651671433076911178535857750381886607090124239925132781178886465115,28383000809649465393018882759134872267275989450547842036611007113321686620,5298052459765330414873746168497893615207813375378179121284888604354141,28383000809649465393018882758599572704107827753261306395830903082185795166,28383000809649465393018882758599572704107827574991894928848280254706787935,28383000809649465393018882758599572707431465788875636042461442769784579680,28383000809649465393018882758599550926035939234349139605917351036800083554,28383000809649465393018882759134828708473999592149159146532119267788629603,3464721778521663255983750336786672697620728401121263149928240246204007,2786699488504505028417515543950625729128037583685143888451646016755978039108347497,28383000809649465393018882758599523698793557159668146449543838672313525867,11348478276233793802085628225581085409108710661699712302135579284738150809532288952978598095103597,34805526110133196975949032622040691,34535439787402737395316,2495977296375096620244014638709,696982702843813119293798148591810379392630,79549735483021384098615448044663892470682959090290238965589626,30586943388243852857990029369288315,51628377770457986632712373365232207383334520171829819098965686,10304583307029900516083011270190776,380875801507919948475731961763994215708230513591186448973858071848165338556089,232513542632648420499610687558447521186093060834544906718679548903505394804410,2786653348949409575093311793936629743580946770288160846961456285403955569073727167,422939670229695221677703914890347729627941278639116922966137808682,4238857826918198045750607128365,1904778086644110143632662113743755821148551761284673176567473674036088458110740271,3464771155711448183839043805948723213918678902949728423270769948534774,3464759635371741635612692436997122231943340592717972529489903500044279,15603942077645262670424838705896510340882638527304596310175522202711490108739867289592,232516856279762399412791805196926587173295794699181080348638037130964737894399]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4009152952511581767632566910113263264294658242438903849152201233323128442631402896520146056371872748471935115568410087898477781737526456904064836327600028308287687214674803942659396106478931231048198300358653979802675061332217184475473868927897237379105296336276077518975743402378689575398543698642439048827099934373636947214502669033908449075807145515576828774557994786452315031684751707325937363774927438427139092470334215317708160111862304907109943065282463899636758785338581446005301533775645827144050889886488577210565681733590838833030455229654012193238374156564739097597391525333292367170904922178089403059765910319894257430529269432966528680173376277747723701642132439942906809237499585918837973738605448868723727303876802202392957496907191941200581684775534146032782541578147198538196952454727072221287350524246382456370008160813117290958114472601623020301044159484666426713889180290071832162022391867014721744097523432004432183466416927153038245756830783526532599977772230491264529252576831875107005835514390669218118854945659632548631759382450153494305177375739072051167964559149204741873649708268665212895553440155721261722914648498149687911402084443417203516492352996026510520990431421547617292960202412176138778918113221828409633187837562157341370491465490793067717427923402521546347845171116812892610798863525095288294553128732005385110696374013473317897434884636909132140828790389188877806813690293366402882984620145762228130323600072111631690772641917207731320589714973975980677368582405705942121827171238245517505966939158925238108601480127131022861551822807343349826276605570239310408633900342513196475124520054477950701653204567635124911685402902129207316189439419167031435379953682840088993362813924719727770883787263657175142256939910208604095484753488908238905224774678347517475305800813922988892721154735796637023294014090008013947174394927803035999728114714182771879062074476476368024683501963114059175283257407246499545146732673708805476362296481845845454049791924142008485582225469304913945411011606608937637689621233569002348682570578023872260278521165845934417396939510349724015448182759605453567115124712027853086201984530923686743851960830546935705881679289638927009593171438032746109338971265826863045081132767408631647510323809490526573866786667032725497177879752828197931670291942395049402279832015591010911027257914596630328076813224042184011847206257453330470778625905460915817791921808586830650887802777957902196328843223624270809966811513401981357413753614065381104485960751461308570239003893554221236426211542846453743124550442944775785424829460410214698568104636284803762455337839654283090163124184512937218999496453737990148253610898918116828430741089488510867333635950066314481873220738860103916898047443647041152577003758584804656803307358942979775929677343726387134909264162510977818222661204187042397553425611579597505984768694296755297697004930271831708152722895003000733091410682498869842792739823155119011307670899082257322942698734940721008616880536776634332715676840237203721777625170893913581862343698833807976835872384529219585725265784304862322149161153763286)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37340443892466804992094,422945697718682639628789527093350001609889530748345001945622554820,422945697007496941554963705770631313825130108609130978800915884230,24339891873029890508270741239015624,232513542632648420499610696553625749518871839851479381238117358390672171346124,51628524925955447460556865430387601453148663314260088977795277,51628524925955447460556865430387601453146597278923833508014286,51628524925955447460556865430387601461612472217135800288454863,51628524925955447460556865430387601453149253610070447683446993,422940876193427025596881841605735231124011770831361264966972680402,34093528557769791252695,32322316867520503621848,36749391376205698672857,1911606725719918924455161407706,276876482852898336198142171,301058836402119036642306268,280504588657459513487665374,3644649025913052998198540937439,2812710998254018736017188759776,422945898267164122398842122088375784506903010404916423859161704673,51629113491048298648085685864649746351811408203585161568626914,20528215268028023045654385540901092,28884667045412752040769228589115622,232513542632648420499610687562832918258574103737487308260078251011101860735209,85080734054259980406329507454762232042,3464772795390462706905211419701156213418412325963692463478567165405419,232516856104524391580379560185089999913784300683641253590736709867733131897068,279812310759717196690323006113727817965,168166327713786392679983757371591010542,340173277405335086476747502923660367325199900189931134400380656269075455715567,696982702843813119293798148640189428181232,422939670229695221677703898538182653733159335080967673254320318734,422939670229695221677703931225895427423567367294458524752422545864,28383081740506536290983324201311040974476042608189190806825308312881768908,422939670842711398418305093014373837953361873951137798714343991761,10304662521891426229021343541242324,3464772797399405032331802063008331817105858240306042163622100579297749,3464739885298825851284389963826328085471315679509428394575375164156377,3464721782740317010817500680482024694782427804031144992477396709321182,3464721783744873967837254290691354604467564075129962962025236670097888,3763488853161065929439658781153,422945897874818325538950667867611157231691067694931826879355070949,10142274488417794773575698454850029,422944692671219279686041492048313718692911136474683149408747825662,127826279228251781041405475263585751843767553051592492314982807366248299104349349094009343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 135510154146525573774361410956901336292525915504029530081686195670999907425879824943517562409530097685636393227599393983498440661169108005420160420438186954486692289846240092866409421986649303027559203138451013847931712808220741938175754509231587016585075599560893450502809811847149787768781542510633938946188126723132070847317834829989912686100083669560185208668571977129313271051128341880541690588183614520679914941696654879518488405265554946900156964638017119562927909261704743620202947246863007453362484505948505454850405583014642556368732416247256987146142436093351141805390549978550993605314679967211253571113912910571118459194150007747554874184715504006349586297203986157539893926560788727019107033111761218140858878118894725427498705119303858939006836673221048306478873869089494598466503459211274463482399465755075921910230407145755196798354260946540334483433643365406111846356682541317628670746725005171520920416370093661947688576889785181371594793169326072249544528532673529950085495748035988367880429996613960624487413221400667209768482964390905615494904805425585415901040139785805190529687548185610126390795745403880945731057822797300601225631389490314040865666246207622164755594767014941391358707533671827485756685684006457228827229838750260344779651592330159166827486318493936133720897504801499938904131340235803821524574798059819976486500841000499261109138431746977817933713599362012887801289485976702113042743543607842781080873686300937338243297632295937995927787220422723067802246863629863085067292657878419014693214756320102809802349952945029219695267371784583534769197904350069634036120796752567433883616874969750457411649758794823105493304329660378146937006565576098169452298729511718582393968567893101741246731980507719634530217012884304917260075596622758212036741444360635425181202082231521251008442107183076515266828485060704424278661458054396309946954912984328292770161786259617100867484180393058424289611698893525221573279316897186448381865220407184131239964953219816320073742606277939905116346265095734978592185867930276444287079258796010142573202280598548197647387135913630610917261630101422590967184309395877671626157696187327120228112362653603476060071923879631342308703789124304369106832396481444493871710585093398881230082922907512194054204855401194157224155515949271940561254817763553118764457094629931741019709118321102162432855995564130430989309994815200219913456453873106128731589232838875289364922369028934104701587318587071288646959492773077031491529936885464631224196688253531936625298464524533037653649190411161129491600807805429383281654877729361346162310916757657112082526855637664568630053384811832024978046087573787547889603025198991026248295987769265442927934213908678680106991721151197916811005582909023121102191295958075174637120161658735754977222456147457823398574077716045125129488490655762801992100569051774407504223389731490839590055227887391970033621470598469421839728716429473617992991752878556155419733850715121652332301017411304699742549642793296292719598142380297321435277242524178095816732)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3464731657776210893735318488331542155166571319912730320582983086942745,51628377713585842489954093166980074950541209846907320990607954,232513542632648420499610687558447521186087078902955309904397235124830099090006,377257298719253817368745368481374674386826924511496024581426145554885449132638,3783299521305122719464814520928,1257883702847082989287178283626,305895129976414305964141163,23024130890689000811131,51628524925955447460556865430387601453143645511555901921077886,6302361055265801686322336205361353034783697006651738860162,23041778044314926414897535674624645,16308968923225959355039567047174821,2545511824383725878373986642598,51628623005671524557487092855760527890049859575066269652003495,51628377773451142030589340316882197430647152083058305858448046,3464762922362628348168980088766170901720075169669971429976266433538736,422945496459108248794452606538044967516544010963787637973946116785,51628377713585842489954091173138140671317333730957997451782990,85080896392775852466333774888106896210,251482546378121309395004363,46051916347565163253020674863449056926668471937994245726582658266385263568,51629088884306812644186921756026840874199890214642929359399889,422944692818431650387718142193916111073857292122648920130783194067,3464721778521663258982021838062198733437008964403557024136513103244246,232515751771192303770083412711602571420851536473800180604284328276247084182488,46493628113759759335416499238768825159696432184182887070146153313138551771,51628475886090466288643578417215663837876829086073989906213852,422944692892006404683719542660476342212490676364510255865730083806,422944692818431650386826079716208069802846343805290924577129933791,1238070616261937829774353148896,51628990831541923248567201772367131158843896568250456367082466,307104349664727077663747048,3367343201196612523255367609323,422943688334941618182673169852198891036870551083466583219665021932,37488324131594597608429,188613680544789860449135598,85080734143383199721572292067683249135,297423793991242603572079600,2446464529916591988832194571249,28383000844207672616348284633817040450659026261753899565313439903516109810,85080734143406167983456963770077588467,422939670720111755149033984345706075850669032212344236767144487925,302259940063625287484910583,31437053287174132050936,28383418749713907672944728891885840940972234104098298694512069064982440957,280499275220463577755429886,35130005011020017976421185533717503]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 68943956777496743711051806580170898727774558499432770476674758495929884159472526212308395796666541726883846456870558449848674137130195131029643843568565806813955956854878110841720359229113539959111328705091542730521127504902641886787140393066413261402228970282427779698825658937806057483678743056659059378982167047684189921628042752360380852325009705744692397237800551013641030241083199231663691963663267378060389733782960592697479452896640745474353458062835966708951214188716265104939979249462075878018576301556147227966246696545000056399186193414216699671735802901548934315731006119276874987212422269048181058991109375055261194423456837067965304059419081834225661256638669072873085244190937900756078131952040735373722491025820895483075450153533007917922034347260575851507356627307460961959549180229787257050257812967116350941286892063760748273710956760054094538843628515562468260498068610065378035904796243786236800273032784778848676004064400489141381201898676569552100510471008637060854802406254573411536403116673312080857329015254506671842155576897961518102884262625909312926614135039504875202781841621307136611173841030426082289919840187323284802390115620378407221312499232866550905138382892158333611623446134888734152140916247975553177740805316735538067978924274885568723844692488483871872293635043920366157693608692421843388984969415028688290322477226607444819683478755046111064229233798317273726151129449763595770136721525618659473140612854824944752118559251074003650066733084907459676687401778466151287817202443136173002289962354303154654143028481441048644387681138740584943524841352714513813367964166540654829960234108044799552895828228584946271498409990599538278071638488302025058310696899732436248455754624490090716607675091769202523969233792145948381433161468792503099181832132594775052975959549199987495853899541751924002432017017279504356471321260257226890968667884412776305550467513264156939573522715742755361030954759870412045520903515471770275248459405912327428580421393755515129080731698186504449798604610891378205515626786781621226141605974644633281238982411037894780322804335095272153549285083142561635552029967195316744437588030383829508335977568688362742736260420652211172896737642919100163864867250206112841706758006357677666933783986717161428191737617310381189886397304948779788967532683895161167111731435666621520081014750565417331940603359434301079993109152455392684914385111935657132965378580106714121505413332150266528837462614337750729680608924325225887659236018213230631841910335022258026724608140509502819173623812465335331899337878307931077722414583158864692203366107767479008336178846277180331789768695352475858669353200205247779370025772883930746040608827667546958752307654340007092621156287836784959823473324119919786173832239594642217009880119391087715245335024607779071642345177330282585085812639831692190786260666062181698667529249427666179668790323779456005416808235136146462103063491141142623158741834786700939533744093426744919760172783289638903838081875122795919814626645311952235190903257254265635628)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30586745259802043801457001245649920,276876482798848541182438401,20690216989249354899680421005208578,422945697007496941554963705770631313795424385288021694385829096452,454594036860887058217708553,34075567362503164062262327970933813,1399409922909314256465945662142681466842217,5621571819771138092409750349542131178107077771434790384044149067132090,310731423892980920827292860,28383405301005160196311212157063325231298442952703747270098710946821090531,28383068260527979848233572789309972581059896123700838085828254551271451879,1911606726310340835603701607656,28383000809649465393018882758599550926036020373895911853564115615823998185,51628377713585842489954089178971351141716297723282673606864106,2268180606174307294660212993264,2060180081139954184440602864882,51628377713585842489954089178971242183644272021743829548543219,2109704938332592719011907382516,422939670769151612456742427813173180699651333720644355582663765237,3464731657776210893734222183615900662992922101557743604131762103823606,28383000809649465393018882758599523698792096776649408632569551613050629367,422944692793911720271470220651571599184567231557133007252169862410,249915310332793356762895686434809457935,28383378299914652080588215015939270743150021302937475890628275427052268895,3464767863898741826864186705328156074686329477961525036323902819052897,28383000821169202669493906903363040682847973546391261221250413003867073894,422942884865919488321981507338301378685416568698105151534918479350,28383000809649465393018882759134872267275015568023543260016402740521250303]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 527474596762181025914118768921171119709214095187319162793827426028152645559759750453295388685757035349881500468836907208455308065816439816595366011087066058011534728265927959923722784209592753920021557527832416726789208860618152491859839719498839776648494308531874964340222537442042916956235221908508939245602508208774475042316351877358948257404818891765129022173379049689751975460714376408163662441376392192692994209943637488997016451427400866368699839847216885909104131185660976795511703852703444877806885489536225333917942320826151772746800636108411781380566585834629583880627333987152995484661671511076047228535201215737061977672505234916850276145874388673990501930684595028353371220543044894278063174538315968986967465679235942619460452719277443909601571519439557576784531350661384111430220785408761575242077441092084106046383913386442741197506118811985134199950218284402584373472037069609107439960057784797594923998951250483966553929660588072599600450750214198414607443384530683993299089284710247352939774197224130168060735266997142783556027183019401739189643250923235024609915145587178253399490971041118761758698668953802754148509773776399971093053701116464900070444448731817345564637751895459652625272398236569308912925752743247446186379171676305858409053602565418494517800376417126652788195836536985219878568299682911095447865566063881730790406644497495119678905487368485075116364104502359279267008681870397532100840069340218503308310121800888385882276853669481405523718588756681472325463356632830182115672730069738833816385746089427105896575193680103205931227938138056987262615606524744172531343862133521225078180706176622310419006161091428297776549859531908121575493363030948332087480975188686726085540044388714868063608899462255509080911675936108586660855059107755380527426629397260614989806441740183699084761871067179061765523984986679079882208757805269638770934466090227089455552511941998569247130542445283355216266825537725986344375417652601456811105985128453384148470183071789697822682223146370884946082361868644365418576120926695323877051259861155085177092156576452871314103792963360008854955773914949954228488593494710366086831652715477874823725646266576000975339302360726985613395276221692228632719859764482893620899546299835492479469790550792969122702734880111348353320016194795415581929048734510378986609161926013473106511141736511877130521152722381739099987591800293049538022299911139914976263463492969357037830968484741059107176944789625529726583164820315355679091523103931814456097882108415838782358650898153731982577490304055613343827673430317022644196906978575068161195739432729707968687840226207150431052924380347388078622828785124679924110329489441738231120127958157662892238162281654361469978970713201784134838586007062280490277815136669892069342814058517167967604372931457250085103188079239802037285748591244209221144485357368853146067884388059698075389924631906797)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51628377713585842489954090508523875383810911636915089100975617,310731423965091317998464520,51629113449147779107083963151293062200511708074557994178096649,304684285785468187633430026,51629113449146317337668905824006000299283664728887713542352395,6302292207212224155557592544501988250773439091944554147341,299847992139194518105271822,422945295861556961450678352495567993803504084692437071114230214159,34979134528229899415057,20528215253519584936564141585772050,422940675326144552267022619605028330906082513311530276001343254037,2495973667679122206547114372630,28383405269740573607217278284304838948297764031093790211944310814534970903,6302385000508315472733201809494035426442729881781128310328,10385792160301605530040641994403386,422941478942358100741605793535091002584070791144823212415246577213,1101550599577359461250133751666523394742754878183452227,297423794045288006177467974,51629064364378158789965188022636705360163422810377349204225611,28383297420076056846598086392532689486187360554774177490516180556263632462,6302382007352962219044025328317751194777668060958460128960,696978712644440504751394697443645699272400,3464754697251131633725906246274060607920952639936598729059723587792617,769322778486994542031796115292040580285556589032025834,1350395305665283495510594019418558080528110,3464731657776039245254179188980415299043309318280339003607533649047296,3464721779927881176260027514252882836537501478251811760205439763394331,51629088884314120420004306031092656925061539186401742100541218,25680462072491843956516,51628377713585842489992209444373274646017178535491202308288293,49820793185950045498406238728193544294253886742899843072798505,51629088884306812644186929732449540545525666302098485825417033,28383391779892003148156295430885356452096297425093155001338401422319202145,1050916911656516689347700029409893630750585,232516745730506028279871362495114799660595212128040750830110561604149752278923,6302292201365459288324473776452589393070713492952946487290,3464721778521663255983750336808456087313844656905742256536691229372414,3464721779927881185240955432539437665844167868570397259120053344186367]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1686914275033521289764059063478052911945333545201378075486138901717518020694280728540323181128702938975833778324093817021457396801707832605543898449389877805546604957365404029153212729160761571063621494410515330436373937210635976193553423349649140402371614476778241939887543404348335558983091213857634984281059452512314933518818108976547877215385609346447812526775558660138274544710382569926205800126176427278511214056937294403303337686705538013834115434817980682077159293044937865382492866827208087845002227565930739771919956174915874381810355181074974467638445502058283824915393554611764006836980443680019527321159317820652825919850187306141922203555083188176997832367759429310166830232064010045722172636246832606283747136199271803646683721881817047589289470463098046014311023292582701214171377531721083907565720056558884108259727192996321702808818461147999441298353506369877615638374482004399777325083055470807109430927909288590583311291822300502739016846760958508983173322130844060662982081264106331630652164385031805803472470467796083533397014933110606064031019965256279593339259440399785564286931472261533795819801586667824310950540337027700076634552581913790675533513383863379194832307414270031879631055498826772544255673724632996067093229255221599529068465048562973591266124336435132159366574415923478685484973449497929120623757763161774570789767489418281778332332466383645508535972612087437038768744371352381481971128581506223746268778187161563897460433419287303862700333902432918842605339030772901806133727047405113662281415126794068479896703148924163544475989993321456003875164695117650682398714428551096030353726217418862925887820813376818905280120163885036681569304259462116239590038058014932708442504466463268304034723693292238692437986939568881110964552832718771117289662481980960691833364109173487775341474107987026323467485188722515162865424257414608852391678692391513181936184496185174529684887769271830444958800680656368161869231021907671500169154591526639053570880246108703112523060465943593804381138726658068924280896965579343879251917790261495664868904565176968161566799567899126759614648054037571279836914427007599864611431759222790804285821557559263314989567261527243804962692238364901227254662684431617769615406633386160337676994796377469303307806297723176526377487013862029989562889631398734339061949269948659037237767649206200770288342954493933419700566293867518499223957521486055101385852582867165322307542493224965558497712963298748271310639748822196155888681818612716907285722043047143307368147688504833428047518487962629641188385103393301496897931532119432473075771184874829948602731165322430908933021945444824124317278350198784925570672034782152661508951635269188156097412841956212177717557326857221954730836991113898080629393077467583044602785777372232489488963009189456589391720040544751147595697099503011589771869903571435485618012365933591939392915483169708079109664126694304890183577023128927815427144311573008804123131016134590730897729139515865311886613897945045357736150053802563949525596064880171110)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [76562353603034649393891699720578239710974648409537435849533472846587401657709887304264752407456657417,769322778486994542031796145038869297723122061852193203,51628966284663543373078253088264351936815143658162780495622581,51628475886090466288643578417215594497518150025358108120789430,51628377770457986632712373365232098425266331014762536876585399,6302292201365459288327797901444299992833366659083013632440,6302292201365459288324473776343631321045011954107813867961,51628377788416918752234508424119393656778862156381471381041594,51628377713585842489981320408631408416332942591869621898260923,422939670744631683802888206075451619759354905698780930099310408124,6302292201365459288324473776650696069492848589784929972670,28383068260532600432679849681812019466669219298757914143851040116389097919,51628549445876427985135038186190658331275945200885710504505793,51628377773457719010964781364346661019803266403617685869343172,3464721782539596874858146326085320002440925791018971043044974015197637,6302292201365459288324473776462492913384996535151065248198,51628377788416918752234508424119393662823491254454617254572487,6302376021042255711665672366024660670484878746105536262600,232516414446671508300369150144952440042938209747769807682227411756335460954569,51628377797396384811995575953562833275032334127220666798617034,232516193442515286351228718186264482641054346975141709828726494692624293081547,301051014280030657893315020,6302367041576195950598142922585048461642005980055992218061,6302292201365459288328462515442156180633344309763955962333,51628868204948927956191318154054544973036623561564103709241847,127826036387229559114353006203916497261680600665037956612000566455474649286632816497340927]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 51603015653242982799589401372761548575764774377150286608917098778145811129965916858103063830596577344375302273466183802515041512943673717755656039172514560905432016909880617887012894428207226048839516832989570172991382353976592708280081996196005099439849112197567168524185659667558514672091582623357221477089415497448098280867038174210820681647894856515605695155761831925221459551724299210063354043181846728152351812671777621512876189358080686266684282719930286273583444594221046805533202391453389224428881258269505835657209440450065692360645710192036383679086244461563630008707103995787728060194959564682540113257862786569977808125901640711578041681966914838364708266029406088410532985007201966956367843589045073214301466665432234099001299617879533178949500478264334683093300821221890270364812696897079463069398842926834479948342255951747698022293655277408568574135533911267627279058990049225466009840071795802777830092149032447778954957601808877902904142888410996755897088639756495181858631472705246713652974351610927618409310642022316410895939907470366506809268748691497606917797178830068218671963178187778265211354743313692757650677403892439688694006638836651078307701175731197335686308957028085418884474801717471307768969458560511303503294770701241943077454726513817417698252651262635693439267253988200793006330704754522871099308750661384054446436687781604700325516908908527561180449032943229816880146588976659587727664965577159686659568536028531739957175356896333726097803722134917591780987406065340314978588705345832816916232615753426699792770002644037706908005333727826870081791157904771438564701426069622127716258186857183485489501617660738524346667679284460893898417000031826751304725003224455767196500738640343660305796768051289661954037275957989039001640300200863383346153255464620649390483795180727871684050778308486973977883107740149991724754770084027653189902875077809395043272156475395472298856857566537117970505112544201229777131225983709074084492214005297816360738890675991099137690421976889370406811983327530729016117325021421675741724138845853931028201361143693853411851869475615993266729735866300728689343942885994625815165007320606927160138197366311504355597557176718243251510998475101196589299140321713653754530950351684549214842003934194875789264539400301465854978495378732742089079421100993961499884106649893878950678340663585094503767840937827172451377040728518194132130066869749033869849624761628045386777949057674756928569210370862944976547487417068911151497412336914909928076813475361100399621371003077060314237568762730664956367945308851432574723709594289833344083219565350880642014358535199512282011815196170645520934001145824174378645816592256257791368052977597287323668337167852169996979796554130200717825629288449328930635371782119356262653261317655701289752916143053329985740932264566808288730959417605052552716966338520918606550595061917626951421843909473545517334)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [422942483352195548572090672462599373113912208335393804525581546054,51628990819569301790950954669381298726160669525932333963063880,3464721779927881185240955432539433677105465503871948836527017857299017,20528116175999315512684530439205452,10304662541236600490123030164845133,51628745635250732758074453938313702004742971395395364385632847,51628745623275917709924828802702607144611883664456396368687696,310731128745075742011339345,51628377713585842489954089176943001223279842939201642099552852,6302292201365459288324473776482299954014229163291566322262,51628377713585842489954089175807027782000737928057808440832599,51628377713585842489954089175807027782000737928057808441094745,76737593905568151116417014383066996570389206515747907874239069,42186938393362447532057211580574004359010518449749457258882561307812737630,628634369274414293945688209057316524450490066583170040659654357600,51628377713585842489954089176943001223279104979353506492756581,232513542632648420499610687563929178296487989656065702518410191274873277166182,232513542632648420499610687563928999857859294186601120456392550984201678926452,5163252726429577215900411093062797456330727762593469109016208043979384,5675491713105439371999084379716170439129833506621739986157176638714497,28383297420074650702243587503772417693127067205129700471288325848721437367,422939670229704202605934466321805701181887067366175478777059390315,51628377713586938794664280834901978382980577574214254579332036,3464767863898741826865283010043799559971944236132846102256617954128895]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1246644057571155701003751762167494025370312751767462972265414898145485477570974830564818372288171872496373597630764708493399235104648186290325563770268977805210295478244057180880273559115932679659219500107445708798210264849793818889220835923886889019583590321528693857108645016866262931891481151616191752379851235219197498621942832246739873501309745831546623591643072796273145068270267792487215410521575206109824085041867187858313866037674501669376982268959710310158655517711114052562088545465582346438315065228734055439927568352989125604341550041822009046828739576040645188529822204482811290097473010943421655179987737046010536062460276492728706851703922480931217896874748365237298001495160590031548602263661643831088770758228875420112740127307371153148473550045648234254223380761883082684078445690827106964846652642651248237920661461913121993839711195900823130639397974314509222231118249355614307773876530220614508906832248714253364132345271705381541343307412784270251703449031748920237000634279536492269061276843049357888836306382477351737110914013101927358208791039109069466601671494026191046836093279479959691805968772264501006653691808471984894971376761457501867607707250192525817673566366516468159815938691820231845446734901792138071177828784356956985638147401428960483760771703069376100851242343401929077358137672871946664769534663774041273224423631952136235546978694776866936802480570844575185329154706013503001259186105949521121084448511740140821304754762560496397417560216097814281547758348313671418587819775237480784813033022627775884499349357745280485195731603894701338203859486383645092119356684212175887394869209797247457401329067602135329095796161227841164045820441762461353916072475458160062033286363041696899053391465623044116156184343892290939509144994042718677925439087130780535266005330665820325504522737147738276721102990183622972253532600050042718467286769715842688149704265748388677762722557167900091603351644663037103787341332989895391053719286027845895750512951023819960770776331795444523296007100883522627360352870889093540421021566548633818425096508548201649236479878687659495175625268647675043034306507354362677240157749690648510741701222266063642392633649669931143193636223664197699117082612970102843970839009952605347826458584912129609885237927935319468299779915894730428776187893586735061193488805501240606517956712530244763857810793085713236872362909290530725062396615971631531344099929332130270737305227748786050225255086026259337114696537463638842765695718494678961240581253858862371050063948538617898596674720937623090871655036672478622997435432002249401497613393643851744182549694122727616816377795260166257839034071425155046473809745886649003811487925831483598348338127181192137079219777755807773891224292897352891266270633306444946945970297087832104973699061962415979017254228815299557366876195696212973437982382202358964732103003513415376604299974595605353465588117795654442611731619780027079981040950697662415010152970700461926207108817384495292895463647531812624)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93911471983275700931615736728066672698334037587148]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 205 s18 13312 (Replay.Compact.unpack 205 13312 3896822464502855909541700236731760949891535021596571174431913861866695533985226462425851013382648110096984773091773997813692960863169412588886671608624133056442316305802271258079565014577546779509735293748976123981644835986902969390662361438185073859553673532949729696495600936150834239727487541473312635423282664990385955870557762635700046639386832732455382549211940484948093922139786543887473375272359849683627436276741162718061301573670575276967434813588443274597430472011857356053175141997718603887509395587994914590569148761464777636976159117059517023589625199020420636120602565397732292166453347048667749753576285763532697910015435570675025703932406898781572509767210088255208379339135431762963575080071931384680203653304203419280099759821374263826434836672764153428289080471017687120835155006015117924499614042617316782968270470835648801783092537332898202253430672229929178705639177439433944945457882330669906105576607647883161284965287610745213593851919753575079845978378360050173738126622125175901090330124095329647049691653629771428329669332800342758476411213054039503893432522705778447893030498837067275255883770093661523536196171950010333136936501704)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337527055233424754135371723399984452585430098356667980391120896 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13516
  rw [show get s19 13516 = 231584178501592337527055233424754135371723399984452585430098356667980391120896 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have bit11 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337527055233424754135371723399984452585430098356667980391120896 : Nat).testBit i → i=45 ∨ i=53 ∨ i=58 ∨ i=97 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337527055233424754135371723399984452585430098356667980391120896 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337527055233424754135371723399984452585430098356667980391120896 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337527055233424754135371723399984452585430098356667980391120896 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=58 ∨ i.val=97 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
