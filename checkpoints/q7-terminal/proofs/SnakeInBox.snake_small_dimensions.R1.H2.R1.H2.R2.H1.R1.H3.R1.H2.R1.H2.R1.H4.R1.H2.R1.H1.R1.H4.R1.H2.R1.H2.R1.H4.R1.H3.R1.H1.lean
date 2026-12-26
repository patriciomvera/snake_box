import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 18143082815497))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (leaf 116008477155459)))) (.fork (.fork (leaf 116008611373187) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46731190509587))))) (.fork (.fork (.fork (leaf 46732801122323) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83418980732527781374738436) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 6641530511650192507012) (leaf 1237015))) (.fork (.fork (leaf 47830433718291) (leaf 84023517546408279781031942)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782210711) (leaf 1253401)) (.fork (leaf 48932092846103) (leaf 48930482233353))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50029725442067) (leaf 50031738724379))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 8043618171440365453450)) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52231030431767) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 7010483411371519295630) (leaf 8191210140077751713934)))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 35736342749213) (leaf 53328528793629))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 35736342732825))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 35736342732817) (leaf 53328528777233))) (.fork (.fork (leaf 53330676293661) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 98417364983939))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 29140078338083) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 125906229436579) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (.fork (leaf 1368103) (leaf 56627600613411))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (leaf 127005875364007)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 129204361715875)) (.fork (leaf 1417261) (leaf 26941055131685)))) (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959233624260750)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 62126769446959))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 8855301943827363070096)))) (.fork (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878437923) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133602810945683))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103916265447589))) (.fork (.fork (leaf 103915996881045) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 136901614297241) (.fork (leaf 136901614280857) (leaf 9150449853405299277976))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (.fork (leaf 1548349) (leaf 35738222026805))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 33539064504365) (leaf 33539064504349)))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 139100905971885) (leaf 7084401006900703232156)))) (.fork (.fork (leaf 9298023808194401632412) (.fork (leaf 1564735) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 35738221944865))) (.fork (.fork (leaf 70922862567473) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503909063) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)) (.fork (leaf 48933166964805) (leaf 57729259987013))) (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 48933166964745))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729259986953) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13758980235) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 44535388921869))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 100344827939109294114897932)))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 43435743043599) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 8855446076609906966672))) (.fork (.fork (leaf 1728595) (leaf 63228026200147)) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187708924056) (leaf 1794139))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053766869) (leaf 139103053717709))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364418591)) (.fork (leaf 105785658223678075989245982) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 53332690051161) (leaf 53332690018385))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)) (.fork (leaf 63228697403427) (leaf 63228831621155)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 125909316706469) (leaf 130307766132901)) (.fork (leaf 128108474179749) (leaf 130307497435301)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731273252903) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 8855486620552901755048) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 131407411962059) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712109)))) (.fork (.fork (leaf 68726792478765) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 132507057873125))))) (.fork (.fork (.fork (leaf 139104127639781) (.fork (leaf 132507057823949) (leaf 139104127590605))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 131407411994799) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (leaf 62129856716849))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 114)) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 141304224653533))))) (.fork (.fork (.fork (leaf 141304224653501) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841393))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002361) (leaf 141304358969585))) (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))))) (.fork (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3326217)) (.fork (leaf 3162383) (leaf 3211535)))) (.fork (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3408145))) (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3277077) (leaf 3277079))))) (.fork (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3244315))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3211559) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3408169))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3522863))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205))) (.fork (.fork (leaf 3260741) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (leaf 3227975) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3539285)) (.fork (leaf 3359067) (leaf 3539291)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3408231) (leaf 3457387)) (.fork (leaf 3244399) (leaf 3285391)))) (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 10200743943)))) (.fork (.fork (leaf 10201653272) (.fork (leaf 10469212167) (leaf 10470088732))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112))))) (.fork (.fork (.fork (leaf 11678048302) (.fork (leaf 12885426183) (leaf 12886007872))) (.fork (.fork (leaf 1695751) (leaf 14228185172)) (.fork (leaf 15301927012) (leaf 16643981319)))) (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1695755)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 15301959780) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 85771570872336) (leaf 92368640737296))) (.fork (.fork (leaf 105562780467216) (leaf 116557896908816)) (.fork (leaf 139647641436176) (leaf 85772107743256)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 105563317338136) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 136349643374616) (leaf 138548666662936))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 86871887822876) (leaf 92369446043676))) (.fork (.fork (leaf 105563585773596) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196)))) (.fork (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 105563719991326) (leaf 10603847710))))) (.fork (.fork (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (leaf 105564391079976)))) (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 125355600674856))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 105564793733166))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 125356003328046))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 12885549120)))) (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 125357211287616) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14228774996) (leaf 16643981391))))) (.fork (.fork (.fork (leaf 16644694136) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 136353669906516)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.upC 7 0 [5, 3, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 3 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 50 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 31 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,151736094461967,81369497767952,151742536912913,327691245096978,362875617185811,362878838411285,433247582588950,433251877556247,50583172648986,59379265671195,464033908625436,464034445496349,464035519238174,85771840229407,94567933251616,367281180872737,393669459939363,19596021796,23354118181,27649085478,57720213544,62015639593,62013018154,178140481753132,195732667797549,230917039886382,160547220000815,230919187501104,230921334984753,195732665831474,230917037920307,477242008440884,442056560644150,512430675628087,512426378563640,398961164933269543421546554,55033827387,63086891068,34536232497912903700542,178141555494975,178141553659968,169343313154113,239718501879874,204529832726595,486040249208900,486039175204933,521223547293766,21745864776,25503961162,29798928460,21206896718,64162861138,55570829396,195736424386645,208930563919958,204533591281751,208931637792856,244119770468441,230925091967066,543221297156189,244120844341342,239722258862175,244120305373280,525630184984673,525629647851618,31947657315,33021399140,31410196581,31409672294,31408623719,33021464680,31947067497,31946543210,31945494635,33020809324,33020285037,33019236462,26577834095,26576785520,22281818225,66311590002,67385331827,65774129268,65773604981,65772556406,67385397367,66311000184,66310475897,66309427322,67384742011,67384217724,67383169149,60941766782,60940718207,56645750912,302267762492004626020765825,274910391472258,266113224183939,266113223659652,266113222611077,274909317206150,274909316681863,274909315633288,257312834621577,257308539654282,556419732115595,547622564827276,547622564302989,547622563254414,556418657849487,556418657325200,556418656276625,538822176313490,538822175264915,538817880297620,279308438048917,266113761120406,266113760596119,279307900653720,279307900129433,547623101763738,547623101239451,547623100190876,560817240772765,560817239724190,543220758712479,543216463745184,279309511921825,274910928015522,274910927491235,274910926442660,279308974002341,279308972953766,270508584964263,270504289996968,560818852565161,556420268658858,556420268134571,30507002302834934255472677865918638,379611858025047785011482800,25962752060549764190503218990452914,3723878398533908715133967536308,33649887875507965694134,295012731564574974149791928,25962752021863400147132925538177209,295005647204103767823323325,311907879299243541086212287,23909610725211147210944,2416152770,4026765508,6174249157,10469216454,40538181832,44833149130,3490025676,4026896590,7248122064,11543089362,41612054740,45907022038,129756600832215,116561923903704,116561923379417,129756063437018,402469848453339,398071264547036,398071264022749,402469311058142,402469310533855,391704363136410020340699360,391706724319651455163306209,391706724463766643239162082,31289353326164871090403,394124871286943072905269476,33945864629959086248165,200133935993062,472847183614183,481643276636392,468448598135017,481643813507306,472846644646123,481642737668332,226526510551277,222127925072110,226525971583215,508035851194608,516831944216817,503637265715442,25962752079892577304348280902127860,25962752060549764262585005237047542,25962752079897299832976133247766776,101210296570,696978714916347683765328088780951430402303,110874169600,86178107649,379619974628471217820340483,19797899952565706490440786109403398,111947714823,86177911049,111947911434,102821105931,110876397836,3050432971794649084212494340369,139587144321126226558567657786004550357399794487570,1399406601705811616492400286812954677154067,20203726429766389912307142815322393,295012141304800008190693658,114094936347,4209126706414113260082641113372,29856974723800339790458176694391069,25070326037989090763931326180462880,25475964284228668315065503156441379,461828554846805744978694437,473913975381508598435877158,494455678061052546466844968,24339961177120204072243441976840491,23041778044314926414897535674814765,113021456686,82956423471,116241895728,3050424500902124420003460845876,116243075384,301056917940763964056211770,24989077512599129068293972283920699,3793203039553154290014651683132,2416735832577565334771339530558,291385511383846930658562368,36750364204313750999362,228513546299462681098326340,461828554846805749273661766,295010370147117758516138312,278084965896596592349352266,85080896343200216257398988732896514383,113023684945,102284235090,2436495720376259463441191375187,28042366043830084112725,229723062631056051436032342,102284431703,3773395991840173693419877044568,696981374102783336584288512231770890441049,110337495386,696979375635865440794415236090395668844892,478750269027835068952154461,484784271504135513069195615,3819501137640591713,696981373615926277934134157719443315626338,27747218134252147839333,2466236504464184582819367489895,470287788290532664729211241,3644777174263631533926868586859,470277161668759962972721516,67797605706495997883648211980384342384,301055294375075096216506739,3119739471842978618173023195510,302266286590364541470970232,680645826161727554313344698854611398824315,24015571433298488652639064568369532,3119763660248158960297195803005,105505788286,3763492480381354750471275680127,111948763520,301056475002715806500065666,3050424501049752422387882791299,111950074245,3773381483992414502928971338119,82956292491,295012731672674566863458701,10385831768338971542009828030419343,1881880445346907620353327534480,101211345297,46773449806549502104435078530350984275945695023510,696982703330274003277621201394617241899415,34536232493505190302105,297430878405763610013012378,3050428136091370625695795515803,3169281252668854067275066937756,2436495720376259463441191571869,2466273982050450724810612576670,114094805407,696981374102783336584288512231770889916833,26043228021892487421968038046601640,3763492480381408740881655828905,302266581756288516842918314,3050406367162458202950262493612,25475914766626949163754738743677359,30830530399284500837764638853992880,212693274824684535229209634859806101939,99062550964,301058836456188620449812918,24989077542822864908519858592584119,70456386216624323759461067773664432571,23041728506159402222755218484400572,111946928573,372358007887384040822149567,43204940494870398008804077117526118849,115170382274,461828554846790351815905732,3050356800613450062417428124101,3050356800613450082208637424070,59818018515166774244110451217749119434,37635916008439206875598,30550618707134444900815,1938453072505124126963317885601132298506705,30506011840789780536677421177147859,479948568225676996370371029,3733781910583041524623105069527,101210690008,24989077512599129068293976579412441,479958604479581744309408219,70457359891139638563532955323616924126,110873776607,696975387951878086046353748768250269405664,16795033614405725789922482620338660,115168023013,3733781910583005487027845075430,696982703006230821012279327862065770959336,25475914766627096899847914417197545,25475964356764217491943257934303722,1938453072505124126963317885607733932200427,30830530399284500837764636974944751,28558900509164714169720504127623664,308312981777792938081489393,4248764971648702732978275488242,30506011848043778176258149627236851,22717170333583424789525594194350580,3783299521304960605267365433846,295005647204108173386584567,114097164792,115168154105,2259728144674020607149614009655250027418111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1884025492021484548990218388009237124514554132696362490859534321815790702066684086851034706232789294458647492919991030046645713449475648078654076788723138146096623875413080258048821987624342054093526537973600619738992797465653739732420705451322642375359368237792442087939752243022011960078494440578408383975065567688738382046422347124799863269261826210206301415163668867804090198373280571306096341111328238574196445516992143418130739915127447094008883489547996390026938807763274544324178059425833267416558611492436483887746809133289331203099575262784753535689935218979912841415520231408159679712454634598859995368713426738274755539706342344106615433354593156291843461545043890798783966539002585412658892200306256014494757087699256118692254940046176774285599382695854699201947698055896078035289291354268673051048937883652815110560879102303315740359540359002449905649067723519028487143191208528582536776931482095839505761098147521997168060035667302946161387815386843579351419847862947308760819670812084404154234352664503371428990254088920976933508632427829010295712794756708798549390151943543364057770529588542205708702738289095844697053371925006851695966914770217414628152159027372027371235507767292241607366113294662789440650160812694987458212087251716307746335668335976850343819526468449083647677485177228019874587377186728558972832085200869506017020539237797531332519972991075512167964298935171190818469169649790651038504050325420533478160902067569467279051879934880359279143649124918205762875752641802747905497629906353051539203871690082953495841796743960743042354894555025203116532043368963501148043089492867233853978645460375116302562415782060807199586809919438883329382634608920780801973616678990409495793959154802958562071434896702173819886620082705437692180540123705655370682582507773483884701867290189863427656713231293665614943074336838034667721880373402315217872475885686991537411017279247580090938871881502973831555738664313310410341499565915142773203506966481618216245072353768446263504119064195128808451011636791372699450044591605393076375245748874282827675124641442589795167363270867422442012096213578600023162788729410557924615635366373992496663069660305831422330426270254917362988965996252971274949393863514551045523262774019385162653325800813825522958978163775042311178368355100333373216164790693731056057926125781467843107008503187266666959911850715473832843356015423725930022999651911769459185907677029424770993377968759677602991947254279556209947298889288346631294850323715225595981529689616463024168698800975141385242487596776731945953084639980511237472349456399099767476340216176051024402391368987644703668344856398579256783145578080061032944466976390467067825342582704630851168611137850232109111174504050134916125810915129367719173106960412104648735399040814275376169981108953416572136575637654303020502424759834925191536827298533729615606114051785943013134392737835794702713115966315430511312272261775316324678109263856632185059150157139384852786221252810642835517087994070993643486077023561582125434995870862328803525146641939574025976892968265823841199358759193933611184754345673850882473672533028830835220671314856715229271348110150033629961185588899535883863615405903808212259730222528719791539467817020583087938345018724229641996355967924779627442013187213676746295349370577221730133992446950734189760834836802671066839312520797618807017293653205375927388694947704407176698623678077242500135335462472736342989526578846515552904521579684679599677754797419040908657624714002181514239849545122327275274979984109144219299284195850212923616267978262687934226219437445998136531208991787791289599403376296821374083309609868139611538229730170144222594581140402259040762877943120802796384553397263687744913643415956168082017354772680642621622616118354836512954921499327422105581392373920832639192598377458780709144233261032937304649626021594281286081207659687725479059323502753446149439446778305804802739830929324935905634640704249522436219009236930948645929541731309208725579753975764251567397022879096927010722761218106216201229069534604879684345879319005629020409723435538007597850276776721268292927496098286083986237792028268249420477811064034786884099622786828208469321697645964232558587117227258625069976119148546)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436488466673677722497690833409,696978715322273227601225813210044405649922,3723878398533908688737902825989,116242878982,22717259503954093335991952253424136,82955506189,84566512143,102283252240,2436495720376259463445486866961,379621450313938518376616467,85080409535686973115830726668577968660,23041728506161468258095874416710165,2842457828299892150154004599319,85080734083956028483959120700346536473,77103986340849304360926141043612717596,28883270503974387380156560709915166,102821302846,696979375635865440794415236090395400507968,2080014525801965732134944946546010033033794,3763492480381408725488492253763,3109780340941191465814249509444,3763492480381300654490599133765,111947452998,3179160593728676871368181158472,113021063753,86177518154,4209121870120538982411681272396,3050424501787622185336264856141,305885979562621034839183957,114094019159,113020539480,110873252441,295005647186089369313841757,696982702843971547809695795325185538789984,571742174032912832430850755511723606807137,28558900526089675536221329599468130,2080014525801965717620751525415156205392484,461828554846790343225610853,2416716485041508486718147039846,29856974723799011120428926998319754,24583548243775866126092999677252241,696967412583903376551116235834102146798227,29856974723800044570495402229895829,372366714822651027402134231,372367305118461386107785944,3733781910583041515824864039669,5397335743342004957008384139956039195459457792,3179184781248341394178352878337,85080896313544063617944993504364598042,356648170878889568489378589,34831632655246777520963,3050424501049698372594478256966,111949288263,2466271563903663596975080739656,2416744296976998214634350711625,489630011036498777707058017,3723878399124258614864468775780,32470161148251430589286,99063206759,454574999821002989960434537,379620269776376397172642667,37192743583977506771823,3783299521304906568672933286768,85080896283817780883480220993607144305,116241961842,114096771955,2436495720376259463439580762996,23909826915584906826614,28337117550869238256504,33649779844097590301562,36601258895891119215484,23909718829193849738110,696982702356688631741398027796764844823423,383168100815253521239532163320635263188547134939370368,3464771153100418965420097512297943661810957382297924666953092587492232,3773371812585659403318149387145,680641837828594145062787109152332346168202,32321614270791040504716,3763492480381300700669818606478,696970071039894946381681397786508253991823,285338963446067922303619985,37191446441718822900627,37191554706249824998293,102822351767,3763492480676610709047746139032,37486702611429177889690,470287197922664710911759260,459410703171527897864082334,3723878398533872701722326569888,25962752089563983969364899496498081,22717170333583424789525594193957794,30506011840789780536690616122512291,25962752094399687247816819125556133,51628990822559898579653558618905448039635486714334814053766054,51629113452142761515616046325608615190451702184790719909499816,6302367049980142602906203403525681802083835042276788573097,6302310167971042274831901186561071276169639278468232811434,51628794672114519291834548355051610591482574985579290523243435,51628990831543750125608418223471085831058078184186930024321964,51628770125240159304128053547965376107120419795535968918213549,51628524905002994255505327484236085674572631219302466281968558,391706724409732243803739055,253900693057175954452616112,51628990822559899516333867588211788881279649917065189670687666,3644650234838908650420291539892,32174472685761461818294,442485446296811935570006967,336094070185633119124132792,319167042135229309839872953,319167042423477278177629114,319167042423459685991584699,355439244338615427194229692,355439244482743809409618877,423142632894712303955415998,422944693235285401817567857026219788913785979008146342895775290304,372364058473490014717514689,379621450313938522672108482,297422908529495076428682179,151133585431458815287268292,2971186666981249111185874326469,1267801729533547841065361478598,3723878398533908715125376586695,3763492480381408787059264885704,3109856503562975099229216084937,30911660032861337989466484223644618,35049271596843900279592537636475851,493256788495342665231176652,493257378863210619048629197,4278468278593876283036271449038,4120007120223468589941995541455,4090253029095270880087980479441,4090301392622498481251604566995,4209126711137056274081923863509,4209143638755366494641562391511,115168220120,113023030233,104430277594,475112864947218479671546844,475123491568991181428036574,484794898125908214825685984,489619974782594029768020962,109798790115,109798986724,6302322142054135332881098274336053722458255496594876437477,6302322142054135332881098274336036797496780891786430551014,6302322142054135332881098274405389244990613323651799749607,6302322142054135332881098517843822090382073622014780150760,51628622987707476646961961052018584241783756467255669643711465,51628622987710400185503514264952543179166582037830762291958762,51629113434176155174453212114076881419519973519383737228760043,6302322142054135332881098274336012616618610882617300915180,6302322142054135332881098274336012616618520797428465931245,30255578934535570723822,34682797512225863111663,4863988760683451378,4863953572553266165,4863988756925355000,454574852247070182097589242,422944693235306359751983862483035487028310896873548246434438353917,85080409446566171357655755471306134527]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4161267889772028611433096005669571404079671765199563823774710948609244937943072726868336801328603154686848661964986138324313621819166628063238557353338909256293900760283836561446763658770117084475094359952672479367886807198903704936517395185766767875490905494004712918360942135786883281592344410832483202564074956036544477807691353706210396476482936014495302253804747627511542223714981786895479079484366968730911084471151691678812806684790104223128309616471684906407084960682424302748298528660740937662651915545572017451255880174658737772349356461204237960682481797593551155385728067817771456722381640190962204316326299621969203893431404738141582869710158332843221562383219972005964355514360588037744899454982039531581032773604436350961552216277873776908033000804120716759466789821351444722072835571206159854535341442168639614190513714687670028537254715667669780690392890521655996516888231607985026779316454713331427943784914203095812817611146496096787718169248675229775314104492836273654405969381361506610704999229412952312138584952605322601052177238740488509673337710137977827330015471663733542132890709846608802937613796016567888310877346394742680456128796023842215978932055423774556349925718221612795715211614291177462426138274567281550248448496501295632889513934450158986148708853650066876968421227034304135960213617790197487660346633610048789083971944077043485010234713880021192808144283860373306106105110811224575001276939269643504636482536758122567377054520133279468021373029707409136019152903025197024883801118606683636552063312802645377199844864650694331334266658349297021450252460568860836290251201004176542683302729952471945988075709506952444237310744584830155157341871553708590052725610090916306801960252159825098524449465511150694985207070612287311352822342621411610845824467866890840695871759449517193171962494125004953326119038809110225305790930771173178618789481864725591723314841725363947408950437587313544205308281105533136956423957399202263108768319783467999949556824283064058238669653887882109832429858754151410795969487272581205125411433105845113928216672464560973794397751928897952498678441887356780649577798665595102567184749208596349961180222065292256563955719850479788831438220456888023712948446999622460259822372345854820744435406800018718480842782893115340403765941788195737489085337337941018113024903866279676993176662751233812422476214179116657073972088776848147809861751242845928139682986538586473399322481230988214331962571485843164554001853371144603690554739897144898169830808678403539426432251682355749651957610430185150783348337363965396338632871022608050831514226787102019477618838155225040574238007818747531630835273616616841257221179655081980310046061882562963697382757122299169387529008178114237667767504884655663289583500704240621846891767335471097470046102373313250778594449620442673349842817136898059817945536353097237718736995266906156908260274372605811407729106560490620834192970410968615485572352909374135735164774520370653511845185265411948343813525384290786758854284553166821679990392500354231422058811820438044539228471831380804804474775988993548223728220815904487871677228719681577355559597232076768674416978376724460770901977006384779945905480788877868258350968785765079557237271524595040633166929167644475877452130167689155877984913922461342548233444238942021368392115960497946557692496733633202863899561986120400130402641134653547196845748984984336381978889823634778633548683655981703868187267011190210467188312656781596996731596829674675057496400913141702541057720402205342576248587357525564521130674139431405)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1198451700629332496592531133441,2505885652097600298778958631939,4169536812676645655879899419652,51627593045932615072939924924497284877373908823178790414226440,24795342688717003559950,28383297429953503834165261764669551884633983293992069431662796313718068243,51628083471447378715341796715442250103812807525163422402909206,2416735833167861145145346495511,253900692949087332160214040,232516414446687964351087866358681827841009511313136703668506160576264081413148,2525695107773648276458404779037,308312981777792936201655326,51628794684087140883255266649221181889096147318777761234326560,85080896313483610685307660605618066466,2416739461273719753907621893157,1881891329073773311748234581031,2436525944407211570107343934504,295012731564508993519981609,85080896313483610685307660605617280044,411048357058066173695497262,696981374102783355927101626065837685740591,20852813049848373813026769561687088,373576969906822835255120946,37191446432920582394932,77103986340849304360926145442464535605,279811905220486822755186768686405522487,253227345304788505297110627480798630968,3723878398533656513547049145402,277153449228916991009379161167478527036,3763492480381300674281539540034,29856974723800044570495395517994051,279289906678997778231399493,680636517184281176642360187802761217315911,3060299007143878265346250642506,61149356139072222536005628373580256331,82955768910,33649887725956128478289,305890702469599640033039442,3109852882245806566348700849235,307098446130145141824722004,3109858921414632362678089487445,26043881727984345999176293940335707,3050424501049698372588841571421,22717170333585195676965467746669662,2832520458062155433599218324576,26043881727981984815934859117728870,1125473186273193690495435806302118689965776031868654699,117291216067217618419757989511375169434893341103231,28337495925805704811649,295012731672674566862410882,295010370201160965587342468,631633201055779883844005971854961755231369,1350403942564537833399225782042702287705226,37487080986365644444812,24096770406033785638477357816878227,194660524026999681231361172,696978714185903634628921937929201616295061,769331182433646850092277055909662624573814656600544407,25962752096817538851017280992875673,277154422952952319775224271699652514971,28383081722400562352201886686889236530010421225486974183868511221968180380,25962752060549764262578405214033057,696978715322273238481558189741706977776803,3060342529211758617482721498277,168822178809387606603971444087015478439,28383162633512784452424009375577815734364004287292992341016984576750687400,3763492480381156550297638573226,58490900147502390790198005455315539115,259947093583189105867265197,24015403004543931401038843736167598,3050424501049752422387882267824,696981373615817302942164531988236096935090,29856964820279730287453196325000372,24339961175909212001093382643946677,301058541308287839143498935,28883300220580402643788181124977848,307090477604956506113709242,36602375944750834128060,305895130084535885419648190,23024275005885666858176,461828407020607583086941377,3763492480676610735434146157762,3050424501049698372593137063108,24988522910625383073479552463049925,3050424501049698372587767829702,388084079850297963568534731,24989077562165678022353925388408012,3423140386208715983,24989127097901136785827552086332624,188758245887610907264672341348112569555,51629088914248597847872890131264316310122104306786266441487573,3464762926983458011689515884758787193626501359801627222986358842103003,51628990855490454453275262538238461815114375461249384740984029,261155133526676654541411551,222466703393909317098968289,24340010752750362402902629859857635,32617663014660034663652,3723877189608053051911195858152,24339485793635942417321298967958761,2227012519653604516969650643044061765899498,36602447894566155883757,85080895838114635599865756829499790577,24989127097901136677734560738088178,577178715886279451109385750502753301632244,3050435381382074904257051628789,36749337333015270102262,25962752060549764298615998326019320,305895129976429699126924537,6302196416739553534282508841949720399241391686015737795834,64481527938966921497869624522338571712732813491945415402263820,1747775317402065271117677949745274446714132,28383337896203787335780298600891341702813242499638540801085173672552338710,3050387024349290319090063021335,3050387024349290319090063152409,203121970107112593835693338,3367452007324409046482048128283,23041778062448813709110373809427740,302264220284781517201020189,10225109599637741990550980380364518357369782053277582628140,238184952586128548187149613,232516304018741479188150113477389083990337620764513596466871240939207703041327,6302367044865511293113602047260722497884398918616053093682,422945697718706586699607667752906302239310243601612138341096396084,25962742176372263129407868882031926,5665004573425161177170812983153790784528586044,188755243625473333767035448267299755325,212689137054669062898731228599512732990,37487243005995965781312,1904774467699542336124667553991315253674404903559958852820782848637017168899642690,615300976753017211059428764651775691265348,4413800345921787209,85080490189924980418096507144166085962,295005647204103770776638795,295010370201167567222084940,204721719942978109096801023504969798989,204715229571892842892299866686778414414,36749301299813494134096,257528356446190115056555345,3723878398533872664338930373971,232138552528373193413137748,26566338247969645958527,297422908529501671079777664,51629113365324081352240956038758692593722983127956986365646274,769333740552128573540057710619306463163431416874440148,297422908529501671079777749,95651886626780007656469922551534309596786876902927504514766813778128879961068231308229415524392507193250875965155626899774204255941456762363,27585275504203092566525497039558141,1904778086091876087595618368188296275267173168616375196590987954172846688632739327]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 745301398701451698544063619029992868307688464000601514624215460065193429579347272078286391862813995180156000046402406629962715555325012084633891707247058631534329117048862973203765197327965317794488263558986871750584712176794906535822243899106525586781565015274662104445989552608929701541002056057930268876567401507838004936855597835691931382239847602142338800189638081645468070102148536882727637107453299296511443419036957727597598443867890589838602528198791032221509900475392724414459172190904583600371266669416956137466499995668676764203298489856421661819570256877867881358195938788136300254190548635325120413820956218776435122530465415058652664504805193663154483532393648148078624882433952787077385860184842580509446459244948534968765703577453876052520580791821818588136030428037965949905882120510912347682637005746507875254598599913733828267342813805209819446484868121936651833930346878220065194616000560614197455754250238478736758102891459480874372521891486835173497146677910348582405917248352349733262534565211793477409074399623914399870212543745051524487964578507462202246904470255940516132279679397562015215661207187552011149983643310863195549377632498636480329103045148692849376392472689329975777381088348810952877107791180386486004897372049162654991121833799121992162979674904373313451483602983621781158368044161656677470537312141035288673356537095676787329013661256566932852474174611026571741457142962066508876341958340580934156898986253805899254034765009632787502815683363920602722399129758580577886657457050769022318961856589474586588923011973737247069178180706265648405862395764357350121271373495091686773438787958153356877660351685539361706017837243103239875342981651270046758186772101066700823843195247639374561526941427621656871522578218191886755432408150368791592759002651271432549460290788593729418520626488459812556660868007300946321971272407044079284534895208069221389970359230294829713499644838670131788545023034433442934019252622057799485819360355445508574576275122498846705784655849903174957598480818972065360217099562343677903822496404685461182710093123677250651694239239056507787649944586413306340765942497597378868195259997975489051198577598440366171062757583059296032074574688695122039341095382389709957732539779241141848436304879900053774834804094680437714307575572975704109241626719265386359741614828859866316321066354721480816387215108389862252769083052249269872736062977824551135876109686577890804999257004542519372917521536402875093219726112674974694266587879986604969416985961320608731929242669026041528373147310006515891817404854259387095237044190393343784619378384184730847879835106027390319539042606061777951797016681545283725887707670630660385947287876616730890411825663673615725783420529600127970795155429107797670008852808249124500207505596546926996251030918595970873832899234127403023325615540292458717906991751954173338905449438677766099317841148673556272748623503387845325584506712454886099470800569371575928164599942754935766777091730720621160114962283869320461813394836942937161723493784376264001414096615737557591891007285545151444702286340009358989625070398870464452300265549609274165362012515020253540693640325838640594642458702822648956588745789627543379217129897020307169025681817261771511712957166703487694267441213295997296580719223473701402643614159030280222375902697758377734421969803858494843466423966967494657056566034949030550485052301867934490982337458209352)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3179184781248305345582339823283,51629113404242043478784095873403375881910123788232777199425284,478752777568851908727478022,33832128924828120125821589575046922,277153205770623905612335743204943075084,3169263123504034417097611056910,1904773562742534361958395407191248553046037979313334582324772468789093249762891540,4090301392622498481252409874210,3783299521305122776650427078437,3723878398533818590357076350762,3050424500459348492647939053356,33797822254624552359726,276871759909884328860096303,37487243005998113789745,232141061844209301687637810,37192095100816612955956,61149356139072222536005628373580420917,3060255481682175350000681490230,28337225582264580740920,33649113238778796218169,37340443892473248225082,47815762257045511870267,459410703171512495842432828,276876482798848542256011069,459410555597586292834473790,372357417537512892522469183,459410703171527889005483842,513811036672437910421018435,3525789856442185959491767670596,3050430545678850488933465331525,3525793483957514632296224036678,3050430545678742395942117087047,1267792054142494204109090363211,3050387024349236258299932612428,10304553583165017636569135665092429,33832327020622881016240913838643022,23041778062452503310179474363815759,20608176124192823071773857920718672,85080896363065285472934564519535351633,80427868191265308566993721445680715602,85080734083962073113039159651401111379,3464762926782688883762243481554118860206694641066058471314143638361940,70456386216586847059251190246918002517,213351479175056795790732156204454549334,59819560017913150879960194246011721561,83085512351595613066579389929799948122,14317775398827192630992840816747663542198671195,128617809089700860333219428829049656055407378110304,1248182324174529051580930222212465619796093981994129249,4961077789709088819756410569849516814822457746616255908024007530780514,37045548195469024040804,85077488393296385530404268844738582374,696978714916070380360382073191302124803944,84415146312492507355898273542662559595,2080014525801965732132583763304575209903980,461847149182795861154797422,24340129601038615233457584094713712,696982703574088819461061451322748981090161,51628500415006259666090752048734806726578836746657900269049714,430393531643407235837728628,25962752021863695295038106232690549,379621450422038109479049080,372367009952535204732901244,2525695107773648283055474546557,37340209683300512241535,23041778062448813961316353404704648,3050356800170584100455439964041,3763488851832612035582506211211,2436525943521749829174854391692,10304424795087642664599623622662034,24339485790008722218605243905120147,3464762924773967288589236276891492891383458195347139450168399527057300,37488251812312496773014,36601799341020408354719,51025874083566343679212225607971848473845455075950408483477412,299841940489887154605561766,37488251812308200757160,3179155757435102593695609919402,3179184777706134175465432160171,275663424097700137112967085,307100808070002313457342383,23319422911065019684785,20203696714369596246749858442811316,291385954105731089848113079,2971186667866800910915966474170,85080734143406172115689785660422920125,461842574390338157274929086,3793203037191682791815397775295,3050356800613450073411470661569,3050424501049698372592063322051,213351478877943934578174558548930467786,301050276284162521898817483,279811905220486822755186775288039217101,380830377106427428381628366,3723878398533368230394339825615,85080895838114635599865763428180498385,1399368712297818653131079183533212495615991,7133802972878182392,7061745375082158073,24015492190628864643013307981305851,232516304045709653981007822112702910531910511673821649756933993438456990570494,3783299521305122745861684533247]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 178064783428985975126483137119329562596572128134983266387580042863774038337098552469232994404115478984103209057494020216638396931484108874966587263445706047905783909668183362543265558821462431339755544759997226116896300199972022737424082999845186477314642822439611724934789267019788661855105784335539254933615802410372489959412471884193269739944027919377419970619627919565042255266086781000277718174990047335506247055052645771102490241600024305977390922095639736465059016329210680224238224677816662497371527908465108213623131344094863239877200339269754351316870528001937807921042796415961781177799548555954151870733412468337028378258789251616211882294978373078228974071583085503738955633799085417059387829740994035931024880950891809401840106338192644490453361401951667806617460173938307707113459273156316518879659097498079999131222395031428511117674365704606058975187425959354463438734018284184349064054944971880478356320253880271040646032825012879302431186899376959903644056706292481203818165385774451596007668174865682839104576322199620451644069008232468853477634629974200245735406285096589145099099413963744946457610383696689701370722468483372607676671371892204280888078155927050940585621329350242741068321504453626493963592777520790009700390213346114005070298537045891776900402941385815022282625948678734346922553865912193864106410276367307141796434526093784754049272574758328972555847830867196771466974006128879683206310848568378721997488035953543240521808353192670720585082649437656256677631269244914597145642927013283316555672499970628168757108962940244218922587612718015662967913824645623359586656926408024315175555714083957011038727320710722955600016445643437874731449949656709465587640184597773494878517436738874443815851519705418446657928811027325917919998792027107927452211740372714340400217757468921718202348348411000547809045867339234026489816021154740725553140146992593055725144714400425868362420576806349890935498381090388682876907981982271514431728161074573237491379495511339876807929393742188026114097455179613490170626663310641738469205210913952491564754922026782246939539188594495230298758526881449389358244328049514770345171027826443244433026549579871051341049305450070432084894921214602546224611400760226800104851706773127588233679027683738341142133145995988337202268390967891082817324722089229496749000218193410638085532318705667821869498191797023745937942742440186121328342972634746488929195205313808612358040536537602580636185601752291660651597744489757447175118875962246487308753667963643446788079327131537319256593196000903970424820462031622353535235762486016484055387295437754471163954827179900649395623980514113837820014083011373479862373638695052873404085573589662511117119585233857640661233264854555721329857853258634726275927076158879766631639972369458428427309256043576175433542200121713059090215993216916220543772504209145672455450428047555721168681050451810221385498851038878311840887433166834027596995483925885216769496387016791803302259188726040330446021389149300519812390646948981522951737033943657038634493880823141471322046670967680400711671993892277877005550588859669555565570060630743222392466747579469157202968847863522940744133229508626474443133038494312)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [301050571432061099081242627,301049538324314381729175556,3050406367162458202950262364178,3723878398533872686337485445152,3109815400085126236027799541793,3109815400085126236027799640098,3050387024349236269293706844218,3464762924773918203834232894233355051331840403200870215931327948429391,28382569409358948448246917329940622686053942741648658477500946257795029074,1812555803146926324958976579667,3783299521305122741461758974037,3050356800613450073412544403542,10304583293725074879822016734468194,75109576449610175839352382375251351652,2786653345415378395181513598684626458935866761577197440384532317871803705776543845,25962128096456822802554302876915815,422945697718697604310321624571585716160913012143446849364627462249,3723878398533530359980925163628,128627310138254399668458335252754284172585120602221,1257864358263297914518566246513,3464669117353387261747429773968403790545118991042512474940127727196275,9637101272050067831165585211117235222358049219052432398452,9539021557434650944230651001379615434606449915232681859189,9931340415896318491970387840330094585612847130511684016247,10004900201857881157171589228176433664955460345695632267384,9710661058011630496366786598963574301700662434236380649593,9833260701280901605035454361135599036390161564011068823674,9539021557434650944230651731922739673135363652551817205883,9637101272050067831165585941660359460886962956371567745148,10029420130511735378905322050067714373364446434331434555517,9735180986665484718100519420854855010109648522872182937726,4327494373319542114205512606576620465572195774846242485707189260589183,5513815960463553770499094013026019108807930891996014178674137077323904,3464669117353387261748891275627512765270781291195311459618572845848705,183031465589107393473513506024625913188717390205482718667459675889522042162683003428542594,38874100094241808638136200640594730598937723778663187632771670114109167747,3464669117353387261748891498673084351851617102796946558029913647159428,1185383429933060363326835120465082187000325171064510597,28558900526089675608294316799989895,56377825827973983312008,1198462580961709028253224441994,25962752060549764244564007510251660,5174273821584839267129660755574919706605918350,25962752079892577376419072032872591,32765309057824266590353,37486108081297682372754,297429254335577019732662422,85080896283817785163665322033730820250,23319494968659057612956,2466273990020326920764349257885,9735180986665484718100519420854855010109648547065465346215,75109576449606548619117637523169548466,3763492480381300654490329716923,29856974723800044570495393638947004,3464669117353387261745602316955346400050622121979870644910805125044414,579274657343784501690655370805927760746330578144090486994442524865,25962752060549764262578406019602629,22717170333583424789534391629158598,696967412583883564673603673563082477541575,10304662541230549940045854631139532,232510008601468505687940667050796350205994155581069911352949422453906775087309,3525793483219698919139366246607,3464741532411204006026189741863000759604694326373515482501707998861523,3050424501049752415786249099477,307090181988747334795696342,307103759549054094099126488,3367452019278331567207791335641,297422908529473087269968092,31436548934595548846302,30992789678531565876379096182626527,37486918606071883733217,307089590593983898610047203,3763492480381156550302202992870,297423793973223808626890983,162183666145628870042725544627421124841,28337225650434301663480,36601799376204780443897,34831578539479455078650,372356974671531139325008123,308307963849053923833485564,372358007833314454061357309,259946208121448173377919230,1257880076069948437562737531135,2812717047605735539791866272000,1257864354426267012416873896193,3169263123504034425896656476418,3464771149885390413311506333281645037962107708228120900427892775098628,3179184781248035068031240804613,10385802025136883935279261779663110,9817855003816565987181850761926919,422944692892006392990635953792562076297420602346098799783823448328,7302192384999163925776390898784521,10304583290099183026836451752188170,10142413171556249846133802480867595,10385792168770284481455795869620492,10385851542738455350496855082735885,26043881727983312981501561618962702,85080409446521439331226377345578440975,85080409535653122159773757137777596688,422933241864427161456149804964715363999014262872522853559937734930,253908023169185266345754480522927446291,143574068497001461475301993630702508308,6302196411258386985820150310208459741813627611030857095445,691528878591938620259518656872487829772566,9817835193142076304396682053720346,9168609895973645505203130618911004,10385792168765562006875540051237150,3464669117353387285696691729457012401416783688329190631684703869147424,4327494373319542114202954443406292340956630005510874379719228965198116,760338926806962954101108272513002390222388848275495205,10884026937243897532069148304969246812118620456,307090182457185464495020330,232516304045719526606617304136549091000498515463459387290376701016355057867059,29856974723800044444341829394274612,1267801731894731082500184086843,307103759981399656179079485,422933241864427155975206481771616742169390480441140439074476333374,3109852884902137712962876283199,10304583298561663710102259663935810,28383337896203787335861114526179955524869215808178756414183043127645215044,1285060426521840917223159052494453521684810,1904761801283174137124207833553780475586332010673592898505719921828192751604635982,3723878398533872721526152501584,232139438260303713386568019,307100955878227854523046240,28383337873165919671942423861664014763426317378993018978983362186632927585,180784176036588914836150370941794523491,276871759909884330202274149,51629113452142761649420517516792354039666011820680888945383782,2416720116099134423836301498727,307103759549111285078333802,70455412472758985807693058785398692203,94231501173,28337225564670246951287,24340010752750362258767647353641337,275663424097671536925383035,28337225613050906319233,422933241864427155974805003011199940090334443979358141742277859795,2525695110135119783458046679508,307095495407766263199209944,6302292200999905391355745600922283608885337797616012270041,422944692965572178783400974341245800718848185567798126950865082845,3464762924773918239752462508686957894185894787271727277641116646021602,165507384894864844945265952432606910949,2080014525801965721247528984259043729512934,29856974723800339592255804840253927,29937955803358223295777088708581864,304677643768475413676464617,307095495407709070072388075,70273640662807481510214613525977253017684403963364378814492452614825302731602670678921931359737321983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 71916625573303994122969702928348284547422810654315392689467637106783216400991779078201676260444196767513657634959731521987258028098418195713211670018684753838648636901455334370039534756777827609884244036144978592444545376989952095026268968648479606230612695325472172354436104112157395421291918410318347307384185840234860920120104995450014542417907913136845950338338548373839821903747240974294092080728770964743115507692709148994829269255402371438713151289159272718986698410636803003698812856326935621163964479628816222404162476685637377071500380380378589736612601408184220372070016791159730495056702401860721149218244634086532811525713041354621162178566655850012968260568208524570629702462786089556098264151831298841465224508597810453616153230896207334631318488895498591159743793391951079150166181487414712608637301424926677513629531163279333492856099036804826599024432515625693124017713745054602431804054850351131174148956495414327325139308244051894779261111355197514815274585100436376056326554932886278594314295739200906030983066462237825564824078321169952471549400252825538495752010127302340716976114790968982407623360013798605887657263750470270695745128931275460096408987828014706548344022366706215222018156879945511499804216659443972168403015438929337688403127638361680117371047185481911234676722084284467784512469169176675357550113087795680705091853871035586516079847487368205963868672342587902882138550432488966056105251900619452922783437773081957389849171143626201798277298287748803429109176769275476205279711357044493845876716708804094160202527976417697962113957593510844976196777925223920370207299016721658099093048371931566715276986862895797386674705547703327628156905508715920686092131908869294004148474849586281209790413532580349647299476147690914938833003386155332310477371643294313636566706519909672970169415082311902023518822420355076652349766379802529173311451469401010068251825051576580932173409714279632446305928220246214700372796372558775431305232827224763202590195904864302465694328887266277038777551317931104253362076624444670129412458868614275611335622783287868365832094358356138121185928062226184102827497886800998953155947462983537522205458188203628746948960405138910197360296411672682132910185227403579839105080729199786275926940031402764150461965331049871821099765534079683797705174968557313913774076168503562373380834192530009880681459666578007451691307055605706147983938539127890893274617737040255558943201064918413514731465252080471514998706409156353539611536698606862299652327050860671255693295588955961445008359222973505611515947091466359533593888532717091331792290521810560714067904385114009495254439832196067953893395753812014187936496196071253848084871010957475408926427464885960142266544806399933261918485607146701151135852444432360123531324577034390300932126000093989768315584459918434705536375993208012546113870014875630785049063449688156117822774534009483610778578997510998942377249148868133530728387719960384858509087331342482323112559409185718223722690161540598610597859757944353974899035745680021969981626646515780652181900098356437452013939592750547642250677475328884920215841503108378446788139769043848065056899063079428383559981952007104434500259370584832408116761216860262290633976158022626297489024582428142854156889084189549231351517500130900255029872725496817290550273667210348991753508183075941791477358816985566324502099749130616047108785860506497097811251515368364214582058809317691556060717784767012862295716250263558659615898082962850375461511118632826833358569904)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [221259253295808386007865899,5665004582732921550186603573237286253338598047,3783299521305122776650426030753,33507798548936882687172607150037672,36601799290457907305131,12133042793893494673844923473066356216504130221,23041778061239888141703923252992687,6302292201000039277500686615363320549395765998722678692529,222469359995293901565762237,29937906280926999404423717328132798,25962752060549764262578406019734207,301058836564314606005328576,17039446328262478748656704012184616183400798914,15603912439394650817543150834917874774557924106735950210271727261247841253313788418762,23041778053987071111786897221491404,28383337892913380822991295008716581179358482023105236447936521400275606227,24340010715273661994849125444524758,25070088303933818263084100803042007,10385831787681637027841510403775193,3723878398533872699523302988506,51628770125244544032047498242026218576975751371078551775648475,297423793991242609478179553,20284846164660682256897749648841443,3723878398533818643129607953124,379619974628471217819818725,213349856354515998466567698872810674924,5709649624617486269012535774159800679548328685,304677643768475411528719087,37192094951268534360817,2047347418577496177410013833326671870892787,3723878398533656460770491013876,10385831803403870842890248682511096,308310325320554328553396986,11749085873265673355719667975028826896550872431765216203495294768784503291781097742111221444549374,7356864657108652269365480748969000631875487073963955329793,29856974723799454148540266781776643,28383337896202982959514820044589970080653400840743571660949072541335853832,85080409535653122159773757138315385609,20284846164661863190820631143324427,23285474029140240721545706242743057,93912542413588082674162909300441959300973335059238,23041778061239887655308564011522856,3464769509604289084072393492904550188997198520705272035723586563382058,279289906697023172663286572,1198462576239126330816802364208,9219876341950002712525980674395161955936046458482236529462,232516414514104286064218864953185983914465122322476779625982963163363647331131,3464754692630277390399723748730130913119967992635543985620459906833212,696981373615817339209939120385329359100736,268413411801705195739519811,51627593001028706098635690547105209638794807164975079217109829,34156647478486546852604745595624262,33502710378242754943815,4152254731233100664630290959128987638990707059465205470418645711723340,1257893376615039338133457247054,46773449806549502104435078530350984275945426688856,212686865038518680231740483573186861919,10385831774383895787981550281202574,769322778442387607116783004339420725542055414004423577,459410260233473144847768474,20608195903425058553630601795607467,372367009952535209028393901,1279411784298591186250236436066977460161563642208316409414135492739983933084365578591017933746,304677644146914148392278963,275659882268902548737268660,217631442927400348351372213,290170534095326230542195638,232141652194122239212690359,232513542619166801661453526526418004451660972176379893351429983086314160004024,5500252059768935690411939529573619561904774856086774503804313760340921,5351972353099607171541270946595011593199770561762801355158243903970234,5244132566431004612362602886246933070505221984072639065233829462973371,5459812139768209730719939006943090115894319139452963645082658344967100,646734919404944566888664174367794474053524378317055831757566385085,640152901175659742720044297637565072033593434854521512304171948990,666480974092799039394523804558482680113317208704658790117749693375,673062992322083863563143681288712082133248152167193109571144129472,653316937634229391057284051098023876073455321779590151210960821185,370025925411830667908495122034819704429469814384119553803995945274854096018370,232513542619166801661453526526418182857625218877396209550179104056123540511683,232513542619166801661453526526418182884852461502711252984212506778097581202372,28383000808003759968439151187306858081796803609442369150619189341634337733,28383000808003759968439151187975967554693061538640244188686067107088997318,1904750941136214439210627289304417753969665797696090161526202067473699786233387975,653316937634229391057284051098023876073455321779590151213914168264,28383000808003759968439151187306907087111479732388985874318914925952932809,28383000808003759968439151187306858081798345300370141671731335086603377610,28383000808003759968439151187306907090436091492030182691807236245945752523,1904761801283174137124207833556781304224611439534469929963768095863455133621197772,9479550747295836313641059131404136322887718272772246755500673381952755012156844931024998973709261,232513542619166801661453526526417781373412307944141795589093234816046908709838,1355848463355920025909220346241205811977167,422939670205172299868451821614904077030334181446453363064179694544,170825919510367528682519032737989827537,1901664511218371325344709843930,20608047372383075150440387090291677,6302381995659833914310292636796635145422746087062798048251,20608186021667475113022380504488959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 54650843124456126024531636585363340631603210654090904244374536014557725055499099860294667990619611128761123733819642725348276756006290926579041545708639681769583122377405815830936457255688893897332514395423239324157799173046423887859287324118792312011751664372130095714135229085540785684215623627426595243909818988056358904401555333944904973647550831921353902384128810477476670970051377416226253332761578561735422346157270600544172599728572387192857966118346650053869358046063679448700035408339275461857630985724973194424729027030491380479285592297362124047229993148880473896229374523384638336321643505942235397567516203835571946999294954088156560428323975728232650111479995762007212221087359300120054094855445982695125951512419679756134143790787434132868770122678923095556310149159749578500482335676080969133650564704641216834750470164476419494227237232179790096778336923108830748643379073311116366461932264952050509348806090317400941918968963394229270231075671699264302680789624384215321065204198568199166160273733418580516788755336412533388316930583022654794644380612588728596558608425661853127960480522078866117708327695837378463490550741179650733392389431035813180693432697400898018607307467529481864285536633784215411159064461858020684916847856049549642351711663450662607769659182493657056382843718045831525632687152923681061156460321552891724637940901437931888161527792933636143457048948725750510381177003724752204632840258489485630043838226809614780563080392468698507335889783833923269761150775506551523779428268943748691460049127266744031803865998239244967525617925350561396953171039397384577876140491111406167015202926254182228766851987413267116769759752328663059706781521063581159554866578793279083436071423623405745998732356037910005947811596488026636341395890158861073399589278810042445636918462438804831045496096211718765190532754469515768396504489890179594775701507537056610342646651198656333089815540624990426155485637625490178252480613423443780831802296792779109489092102926354481998933417223735992171086175553788511483000994990841789760869450124304925321445710894129438443673878104509595018023018968162157916571197779586548415532803678508974526421354848521192094792975278891566707335180926674671902032396944832857954077230936164397174408078548362596105519743476126725587484065810666634229361312698401837003371161058406316197423690523468690913116239674454784724419825742898520129986166909746273352827854750453350826126177349760677282187493878430737489600706332131282714304389335258237349848853282197929293610192642821443205735271641039794853613956661589651725300539492219525502255239798470811328207973604681052982668540917461756683792025971854020485435204955875534757370945818416075944605585450610364479692479998443631779509141382779574030155501367281955661137188333247444838495827725270934289591670827599767110155702023960833825349152944532460136720242405744995683495023423466034600754551242120747942498533403569198501168904135850625624648108640272069605870676756719757296086674253550671710222665200586745474422638487727467345870583631631838841576508431396237155324891478804254554195856643244718088269753823549374041014164562102834623193598594479756521707731375982689479891420396266948217188743931101829507832758584)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2466273990020272877568820812865,696969406425897053925368457537443566361667,3109777922941762106782305295637,20528215254728510756178784722492822,1904778086643813569408577065633479241861504998007356449735688079958589770219036056,422945697007493948034235108090921354098936222956558911289102343580,28383000808003759968439151187306885309040645958187659893184632063101377949,671417487764762657520988712106154731677828961924546975816454938014,653316937634229391057284051098023876123018867402577597319620238751,640152901175659742720044297637565072083156980477508958412831366560,666480974092799039394523804558482680162880754327646236226409110945,671417487764762657520988712106154731717443043772047012565970492834,651671433076908185015129081915466525657650213384444054205787184547,659898955863514215225903927828253278182563892712611953522530229668,640152901175659742720044297637565072122771062325008995162346921381,646734919404944566888664174367794474142702005787543314615741357478,28383000808003759968439151187306907087112453456417061233018459649059462567,35450833958894656383745428465977515584765691867954483823339261065306086825,1499393766106204931248110976654257016151998184225934134029869930456047792490326983890165702059,318456628403427541174788647925079677962562736736305746000776543902082012290477,28383000808003759968439151187306907090436091492030181953829386906506796462,79549735483021018678604624257259196413984252879016200349588911,22828264234593452797742888032465696473614027523542953023171657201415508203319832223153,422939670205172299868451821624209971193885470035083651497855983026,28383000808003759968439151187663757121912010162465703336077977183220309428,3464721778320771480522357322669300181531974879129432791956539285347765,3464721778320771480522357322669294199438254745205836472169291241889206,3464721778320771480522357322669300181937999449710715660579217465580983,12549970983939245007619252059651833932292451217978989220580684527979127939069450887979761804811705,422939670205172299868451821622880743198100554162233905229048290747,30830530399284500837718460707806652,422945697007493948034235108090921353831525456073393979957149703613,3109777922941762106782305394110,696970071039894946382862043457019874254272,79549735483021018678604624257259097373945407022337270853574083,3109834742898240070094595464645,75109576449606548619027552336482541002,10385792149422749001145461331369423,290413231791265025095642549993288119924402099384627236742350996675705617292753,51628377770457621212701549577827382576036025254750253407968727,422945897874809345707470895976293821902199083885185456033370643930,1904750943344854154963136300042814699362673613256671044598308279762033901732929023]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 123522231276039540652445812554357383418743727566454438222458494225544629317775161672457393847186851375615709155469457804892130115504024982361068800052208828792731468242289907468209243211127271693330185399656783332617848962701906618901094833650304368984991700701963392522390042853765631111337408371338321198050416946956462293279807915864619508938345643791270954969822811124699010480645110117664982381903324396090375503314845918179262621599895107275110434303600387209757033753822634093739914940625120629350489427399844352577991183168742413258736029979906592768548690701173800930299717989049618794248290545645716730763933897250697975881616631644507185757355579109921931655879931400004318514404080973443072933402996120922899226971674380261784826069474336758293435175498145556422997551538997750521784903633359738398775381079265308591099240539590085179640470524260350921728380602989621465497642810711132413227272569073157315481447102960111184946152845238174259339491353703517045609684267654354492428876409371139924633272718654030359889672997960646739520356420508765568673835953608921785082877805392953424776428272586430964025220244700531138039935304170287101420345576504252439179928077172531084826903525947605496130485242001775362166457286992308097716683373609288862436857256934818797912828802219955196797110138717744109855626453539554024485052527267102340091863426022413040890520621599653567823819628484070980630356126867495371501179708385349057600898471238052062482158340260442471058789089387138036804715075063280956992653333027725373116255959316924179069110147910120180761322662519778663503597781239209352171986071148286957467016234354469596736881557217265614477073465795114713835762051597981795844566189870471008367421714544497080164039200462761778036320266542035446909019046430631198480693079559661995306812751412435131644430988802537278775323053971989554766740468550599727449467512283176113564484872314478757125726935703227543855631787830100245271488435849669002993686847851344342498847137737260843256284378094869579747477394334137594077737684896573145740670295809390486431149556818964098439571944200198329374066948877559657282346480267453433767074987835974130329451725351086565354509917610249254049574018434753051850231696825846379837402673307747582298852992341864411176284295806263224529605905506973646789849578062703226226489734224567105959557055928220258758753834268511083614054856539963429420341974278802049222107809065658647825727750841152460623171634981252150199268268658254549781258629850687415533967018918445808345690502676468266683836011061384669136663536010576103126601585626250868838669922673269883439104840404285476725019035691616488047367294052860479128607615262629250671242899490048279384246395090706620820325762174497012335410296146508522162151523850332346106586289610247195133166537550897155374635125401887081999587943113645144556098402285666862940099553545198503319854681412670320937575308532457108559389832847846075475746238991017398764285)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25962603507745049944881226211925523,526613086720496525811351424043105217916416128003286836790426607124,1257883702847407281449993215519,51628377770457621212701549577827412286596968103876850986950178,2786653348949396093474473636775597714064212344181921098905082525867351398175350311,85080409535653122159773765935213780520,35340406017346007363146472372315078216813641661100575134407518212580089386,301057655846588688633404972,3050356800613450082207563685422,3464771155711448183838678385937899426513883806212176355317801836519262,35450833958894656383745428465977553701708997100121205233622761930899627871,22828642209828905179314668497886364940987367140233556428082908325086998147856556007317,28383405307592602724323599666973802630524781335413000952505300768836198296,37340443892466804989855,3464771155711448183848909165024501652374349646828918413032775428251643,422945697007493948034235037304211232283698013583921104385104715773,1904778086312731970692916409344296249075530958438690916548485484587306905389932543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 26599036818770756278814662140951689420347421529671122976720653132182785986962623482379367446160647097652624873505818131070927648472713108242055405109134610882558439122787779629491352792745148450537923636337642595963623093246980660120736372832726663873841938059731038580358032021322613379178903973900975101079802489329124811347733084306762657787092767076156905913045217994038044117540097302971659889497658153847719707790240676455910319770007753908247385325471165020877370147637482498884067395085463647689496662979520336492819418768368368753246295367693443624510879754648096264527562705871245153497438665350960444451403439901235991041709235438067394438607756092451549393149497478331652791345815298023516694775632600748400114029267044717814036749986032469437345071552264624558535498270387653055417650817834728774790605227435193040972258935726687924758874868715567425519618949753837674679896182360773475743276843614764780705035464511112726646524231422629493121192725172961962922841355138543075160418371699018743136009086468928715011760592721044404432036243230582214625173194755564002988708566512713184635520753938169259494398370255266610995522351652380195977795006313457197855030214864149185356964957590115617909221622971993719311986042052292710648352653028229957895488262544974258569684598740046659326879957849748627886320113313791151596985868431646948419490939497001536459834824680958448401475787290471864590817261322564575145174532650483068616582338691711996845064173096016759206513526513287769008334059615346990104891272631350532493525244251816890207987765457162003202684671663093383263669216180574873256789735725237992515397443999917033951032251336900401768049964497499194770406117533338403147686538095167227869660971309510910506059043904462834583500861231550777548665714800643201860827392799062458730024376993108320834630381438764617695102718401223319253165006441761780097903526271516426674465642053587769895875703747008498001002765885049358884636968364338865786472352538100077224797197413277050162491593392656079837398609026531105243096669531594944539294705083883820453534733919161030156725470075167568374456030979122644504146876694555001856815996689532486437617654954144309028950416259671493348028389878000859682219424781058671419659049120627127985011422089436223805197657681699088217882207531543283268496256375484354675975130362769917601379325132968038204981861727585154419094467616863554779132856311998205549704161266266476948934841671621724050183953291571693951712894095699617383962316647139909220841873372117026383324116234706398116955630302842990108275646865493825458173981705542303798152286495567397827590600276960953193702629964310601310622931223554267753686060856021417881970911890077164398483203874764101092697669118047933167991692424002443972682262391550387899584706438208567991510967244102661037582737732380235252970141083480540471878080154848470346867605742193047388824)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [422945697007493948034235037304211232392656082068442251827816603664,28383000808003759968439151187306907087111317473112156660955527745988861970,28337045515256036630549,297422908529495077502525463,3783299521305050683868794789912,454573966659204268369420317,301058836402119036642304030,379611415068972046080712735,2971192714266678324347779588130,4090307440055771812398194139171,22068380863841420268078161786576932,85079273245348761317871070309357363237,1434214584138876142055623532108011095770370169893214868590734224705139561984997282971755782182,301058836456188620181381161,2258260159865171616771486294061,9168609846400750492813478274310193,39881383658228796870613430416479363122,51628990831543750125608418223471085805668274194563131719983156,3050356800170584100454366060598,1499386304254044341713851848923417958883330453881480391836241863975257784123141793397206032447,26043228021892487421968038851878979,696973394109864600422990007352034413649990,10304583255039596334212659381969031,15701102248960152092886984663764029508282228873,28383000808003759968439151187931366064296243681276044235178495767366049950,10385831793726266125914656277307551,51628377710592321761285626746898642476514669158180347891327171,33832178438796863478068328027955408,13203641920893782702312004390577990345501221077,3783299521305122719464814518487,212686865157380271538707378892490711256,51628524925955447460551420247902858641749980782893463319781595,1306842482686674560739539740471879649370334,2379065194834043085583503769554005975036509528217794376096223183290653851616321768,3050435381382128947448821457129,46051916347564962361245213470435048457802077902060516116195997987409535212,3169280050826692269940902633711,422945496459108248794452601092862482773732617299058975535344820466,10385831735697826784412456428413198,1904761801283174137125011351630740728483856980302097839477970334602264854822035733,51628377710592321761285624753056708197290793060243223838728471,1904750941136214439210627289304414465010993626678409589469479147475810112082419992,9817805417297810922429209673670944,8578337507392449790968305861278425710311347006414336063548323822200797972324403505872759023345982,3109815400085126236027799707974,3464721778320771480522357322669294199438185420563636490873896891228488,3644650234838872560057064104266,28383405259861118339452546462483379782034246682525315710388267126161678675,422944692818431650387718136748733626331045898457920257692181897557,51628377710592321761285624753056460623792407687365568580985182,2773112635984218767575747273056,442485446296811936375316833,422944692892006404683719537215293857469679282699781593427128787299,422944692818431650386781472781293056691909442348070215355844698468,304677643588342438729556326,297423793991242603572076906,28383162633512583462580806353935295420663770827334086764423005620734959982,422939670720108761628305315879285994418195005671655509794045206896,85080734004695224972547160525899833722,2832481768008691151386056270204,6302292201000039277507998099506906290109312670585815736702,93181791888968472271571493443029804304738779373954,28383000808003759968439151187306858083790645603119742959974899932054856067,15603719709787868686013458754349634073503933122151324540633736703267806931877718958490,28383391824323840832127963232277348900084876843476757056914748701960216991,631625222361430574600788342190643834659232,249917580774117165003100735619352633761,118395950399195983826317429840086650120174567563687,51629113404235101078397831702174222690882285981611993712730538,28383081740502719616959800037182362268665189038721687142274268107055210923,85080734083962072817891212690069266860,307090181988676964978172333,1904776276950855771248865873183593558758843871244087730845387155781246990618632626,3464771149885390422296453425596099745151012544009572245668681428705724,5621571819771113569487941097465217871012250546013615888618710945800646,17850659869133548515177047356350920,51628377710592321761285622758889918667689757052567899993809353,77467348352629031766975451158359190270382515036619,51628377710592321761285622758889809709617878906967247102419404,28383378341058493021148495681108437085960019846415502938373781778163212799]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4065686876508797120411383660357592049879685951337396168622939733724688012797960621900540514245127141602218533479608051904313176128165586797608596652897238125112133620126084920930548595203215734938436708537727684524893994195818014557289102321677446846549246121709472014541363187690816803975190777078336005472207669550498028480250072779877215821037707873055323442388384266568721244151410173051291083907536805419914816597965527587484269786544502792840182445548704092580038759978996647382041250786350571467806626542421355720340084547913774284826931744315384767863165305744965304769743465592118078790868347610620284571332809699435949824709200086795470535618861198675767762709221421476461839686676352120792180254892022656047728235850005270830815864582459612846816445633750072560847376894186559809658182935051642332947138622089573294714980962558087491852352498270034612157940060604036570916419497447735802743447764314579510528249314577150788772524856176490440216047412822816493468088531536833555073034589183799460897197526225389198435492000268872142743731008824658656722576258897422233475031442792510924459204258390771874217488995602148092519647141300425138690644872783966456357538119748273415942930783932671313926872145480221001815628256533194484572255158705985430042736826678499709054047065462306211925684641313400292531827435393781276205953273170993150093143932412566913776281445229777704601418127262860280619912107942022787379720768436948298282991369076489898377201927170866590719366340394475768486425260413226822510711807838552993218999409214953982415313171473320941529366564639752498584885132069035777405964875045343981024605433083826884557293311748250853042326891520518759661146585682210831560146534425471921880814654780107621664675331254204323069001426749028243639706035929824451892891139726993546496295643011283740021802134896053820631359348798544936786333633167712386284015113415348340894238369205055070304184858347900447575373555173389249313971732147514520465838929411817668803197516739469929142156027357255149796769250349106758535553659819182187780101218163472498157236288846110110643203657305089023556514763392689395034447853126271086270135913799959094548909980603312065695579642981994452691563628824523999288016993936560958839489866170117280584124690205492235707022802998624429116218859619613611862124513453187811342557841120958679739727813536203733217675846771181531695623865279767307085027416711768357539563806564369505114640412717633275219380837162055449108227326902670582809056655024134959117725883363161844792626243273296311737458681562674797990620834887580941389783125097351560655231261719050352244468656603462948411778096190031399415133441917168282951572654069637166119602148104865589082001102450069599594837119390485421634172657128498749988841803060778327782343885707549649401209578915722643185513641663421831918489508491198477221347774748020028609272613840129164300301567406179173854609713187006952369448451634273718005599143879906378603038892990040477520679130391198093678511178185256496519887107345761816155535193293517616624752010244074579827202929741962722548978338352053728355871021410151854106837881323523544)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28383270468361733860724302345857258643621119103512690423253532806772859411,308312834077754950122185237,7356864639569963419348997043640361663040109653839624413735,28383337868228401884443360936520312042275444529394720190983097470149894706,310731423892980938812465726,310731423965038532850393663,12489854733686632744863739597915809468383666757,232513984762302016562259687763321444565796095650555077414140551522198001853077,5338492379766031851643937439051507095667361119131009217961534031438499,6302385000508270865798286796383098524985509172559843074877,36750094003724708782910,51628377710592321761285622756699309472424384053007068509414214,10385851542738455350479259406705481,232516303816527062210778370502059300898577880110118714685323056047557726085962,167498306023457444224735090664144839499,30992789678531565876379088396985164,696965421338087839006106409514704732922708,2003797921751515774685315445775034008871768,6302382007352917612109110315206814293320447351737174893439,46493628113759558443641037845620794425630771455593823721828739900190401408,10385792179645156513637660393415553,35450833958894656383745428465977472017986062147480377168170712239677809605,287144239879220356423263423633149567947,51628966284663177953067429300859556840077591716321599214232526,1295804277808526212390293447419986914378342833722854003450742542288489526558322507537155854205354464229628292785860330170501867469781924827538431]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27518753112150554915013686828396832745292862869002923462645786900005354748345978704765115527774538829421728520968135661641984458953005715877070758507631294942602521618521041109968094159248462357331233401527928196282793739635133318639914874387426917026889312654886057306504695118576065230626979164967352973865402263630589490178552832509822856224823051654072882282756136329879670847896686932630137548711206549743726664490133708004052558909256580707892402668707109639049242474090307298364328594993939798975256463106545165066966457974141186117612555327251425916435365961014370808066770127330542723661756821808729010647427665207139194079506698617550154988547070000823827820745525948656131345652409512095285000946839148078999567938797056353564884301378077375138817753110397584479422872448359453069495561762627954020391121729489601425624392359700078159882933119703378970143872470334606810920733546582952421401782042077964142889723351585877858891694304612433536204199801209894145098678782547312550148973813162316864517301683357945086458949961831045680250891948085221392468056744874146436679649065080432287601816286128436991237956756874316506625463304761652697506662900038143997072815172223112335889280524360854685304360191902548254789164935071764291827115677199436028834214910542149503451873525814551327458675013678689484683543579287568613214050658715499048362069767564477805529023322944997669137590840192565721543670004585596634111400554791224028647018319672710129069485887037474481110416276323324861166882018714107459960524570342339353577050803533842088031877744084883670008367945853505344290314568371557593565016624796332056686765461891136966539022978791971759865824700098445270852939935190214869463415062054700047118776348762925996402434508207486487061703835409763107470228203959908548241533249020373208646004168300761993171416014364011969986226801061674410966352896561548503971085582061521843041610266022088487918709151760223231868719321444061693194991132725737552545677546182867574668354670435756782208643983600859527726141712017907221852378106352521631116108878858523796325364081952276762360608867739356518257541777704943162050575461165870481812463930952790192679848354512791458404382145262992441558033917768888872065956537157125113478695265231973729137601882621080833416880659989320898432719856352877376277441740003847613796514055424064201772977294265602005136725645641180896095729434586954880787041014505363725804518832182368796219807030628619972849486522730581766583297900772275749418318783616166838535314282997404318995892721128392779745492160600846777716796495039782241285249620020745381206997501003067523717071098120681943998322098519630087709540929410733344658827938120045651358227754851522494528864876385802222930911936118594235946945862427295584643034317507226638059952714431464757848510554385476725940670371397721285202934172249717237105652252796121423739733469977847691893175413412163431634506171951806299773039017887354830089326569226870739158)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [12549970983939245007619252059651833932292451217976429897842385476623512938469170971978145877763099,28383337868228401148776656555382532039240107689277424898992484431712134294,769322778442387607116783004339420725650155001349580180,42186938441093329167946304538368808435597019707396739853138653389364635031,9479489619802936764176408357033078081969351489116844467511089829668112629635593509006642549761433,6302376021042211104730757352943486316142636406510299030941,769322778442387607116783004339420725542055414005507486,6302292201000039277504675029547183575589573030632886805932,6302292201000039277500686371548534583640517951529012471229,1904777181576404643262217614606156037311568841782889064858983667947531526392260088,422940474458850106315839525929407399675309198381369404700564563455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 649371702615869860033279300609344340661096428598827441144253425030944554384251249861283489701372313686250730855401765688823442660078890370547385748403199467962150130714751669740886182830428446550519356102139183218761724586701492131643775073522063156868312424536273139667095724874632825259889802133339164940483865289281021949945158019490817358453076891410908634937057981509216496778596938671525092904097503894465322813898126978542674749880414857122198479862731324294062417736130709369895061267775392453935979055026260760212106489265440715093643854580842526695665900571744961639549619984666585077064091396599523963704766037854447334428459698094701085346980858592210998165621084208107280213641563496004931075186979106675612325423278205858165813734315623709947760949687900952323125394592086057068064066899638295372376717859778288252736991885140304164996882134571977693903170735492237995913386344414860590119619215360554206568884383731143060969390244315613051191852603685135004995616514020865938062992898014099744445927509856984157108047105704240402858332354571075960647445080102436561473958806435228961344119677852734631842508308435255065724281991531731106785199929390401588398748608517288371753614082782601020323415098843633313977805989865220796139906532691152335570865908763413873077713721785190892706932755696478460364584557742418862514018637115062029419058233842597704503268360922416605082577986630919576542286435792204652248159529863745723404504473560982349728159188541467771066826840664603395560271226042242257788541828468807120512147452750911081019710051784324612384853172576715759882209848649024016243901235762491603134957673313323572202101719372353672753787376762759118516800007316038817504450723789960453432768784465752688167969028677887363262079639890357346439759417747905801167376186953201057515974141894535332099763482044118694684542263159898567174460363516682743224253042707765474743481563069229040407229384933176272347820303508567961228068778192711292934663407067735925667021970555470401855653571889790933147410615777277782052930251928788361894102522034980898168330017014111066505245884953025345051803439118852465775806140839231420745944298463480566239766559889312484091352082889641170339368704218275486735179696313645662496725049953988192012967002109974328581645492360540398816663096815564189803627471336158709236627789039586735703257571151854865985191992193214172074814770598189981762861408809167989924332224642036634488647461958174718774616948264359093240027976463511876059898636547847440529665228538787608667069297559315892149235692286870282461995059955068683172147124684610505594039563153760131434734373614486546662326220276737580060243912932109598096437531205124897620499727941210026895739664960663426077063302279128221861503304327203310839247924277298204)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93911471977830518446872925334401944035895436289998]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 463 s11 9728 (Replay.Compact.unpack 463 9728 17761695646184253036693461402938671107432866845961768271007727375810378192108317318567366132168080709823566412616654884700510070693196267483065943792276527176194220218755465472607211741307769890487781702665319180001394500818891493066152199398898396377392437817460666534006662000130146607598001187298901554204168600615565788430361406458192871344717871499327675662078779150691352032167733743938362797229563581301785671000629313785323607096655898561187475676831447880805239743739849556566184149032731433302408158473842134695851544677461561929131287516770886169496209461218490248830519369867001592763043512443845708903309933085382484933959453110835330054622009996072159418131125032689665442374131226512376931807927845063180665520792638748964521435791488699259859741915759257388297274492440530657895833495863722396328084971130459252829941219672599563218445599993176766973178582049949999706832071966826769437213581559765719399542696236326121257298221301888977400492684729864627407588425745910214097350361832979064585330067157955804815502356871754300105197845082259622061352886962322839145363439287641630236442456134790047025113864098309421122995721636586690282660439348534937106782829746575233756103264695354367007355937343915073643514251265453990453182473034918288207135918644405390312014719085158073576057676202910196338459243891060745608841454241818856400475174126873606132451759983026175679648732261336640912539962827066139254286735273836287001384373765644004937831830666053603358303810569032632492586509713259450747736630381670713868337525323470623035404165551282008226253591995768360376344478344298498281849035235154920588436000148478679821581536002973521178295774458364674954850322300349084911629043353385567957167136052989144779489106659857312932107935367811230443515115585115397704868847711406249080422281826139914782041621330469663771649089988630207046777942704553716607798277415120324535299316671145261766923456540616227429449114785242901108218077862986977469268750934765321773481254759172548944292980187003572937269624173109564644097240321259578760908402162893961122979953313194893431995681638467206459198601493984063357206434453269898173149826073638202930212936593942072781331544951616780263086196535757295298002135658876033567640008972712204626741738554158026830615624868773943134200585972013592140707242523701184568796599491125324708028019888560838578795864540171550538474156138477088975883664555989081727366824681826229383017841696908298570522842291021290641610119471514565691436795558823042133048704687859995049304705497536099580871247083783824236195193596357020215730183507469349880489872880233261342688342)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520680051600607618564241529291363982050876237118154026778624 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10190
  rw [show get s12 10190 = 231584178501592337520680051600607618564241529291363982050876237118154026778624 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have bit7 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 48 = true := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (231584178501592337520680051600607618564241529291363982050876237118154026778624 : Nat).testBit i → i=45 ∨ i=53 ∨ i=59 ∨ i=97 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520680051600607618564241529291363982050876237118154026778624 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520680051600607618564241529291363982050876237118154026778624 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520680051600607618564241529291363982050876237118154026778624 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=97 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
