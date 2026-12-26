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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 18143082815497))) (.fork (.fork (leaf 26940249612301) (leaf 44532435656717)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243)))) (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 116008611373187) (leaf 7748434236364146507923))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822230220957683957892))) (.fork (.fork (leaf 1237015) (leaf 47830433718291)) (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 31338296188949))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48930482233365) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 119307280507029)))) (.fork (.fork (.fork (leaf 119307817394327) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))))) (.fork (.fork (.fork (leaf 50029859676187) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590831888008332066826) (leaf 120407194820755)))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 15944730714125)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 34636831121435))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52229017165851) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 23641983311875))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 98417364983939))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528088969251) (leaf 29140078338083)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 125906229436579) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 57728185999397)) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678565896))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 1433647))))) (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 97318524477583))) (.fork (.fork (leaf 131403519221927) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 62125695688749)) (.fork (leaf 62125695688745) (leaf 26941055115281))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (leaf 132504104607889)))) (.fork (.fork (.fork (leaf 8855234388183685070992) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 101717107859607) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 31339772813353) (leaf 35737953542185)) (.fork (leaf 31339638497305) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524279021593) (leaf 94300641436780481776779288))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719513)))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 136902151184537) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 1548349))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 9298010295745849426076) (leaf 1564735))) (.fork (.fork (leaf 69823350956091) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567)))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015642808479))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 1581121) (leaf 106115691421857))) (.fork (.fork (leaf 141300197744829) (leaf 106115691389105)) (.fork (leaf 106115691389089) (leaf 141300197744801)))) (.fork (.fork (.fork (leaf 141300197728441) (leaf 106115557105825)) (.fork (leaf 141300197728433) (leaf 141300197728417))) (.fork (.fork (leaf 141300197695649) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (leaf 1613893))))) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 14430101703) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 48933166964745))) (.fork (.fork (leaf 57729259986953) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119311039013063) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 51132458688525)) (.fork (leaf 59928551710733) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 132505178546321))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 1744981))) (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))) (.fork (.fork (leaf 1794139) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 53332555816989) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 139103053766869) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364418591))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 9371954918371161129118)))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)) (.fork (leaf 63228697403427) (leaf 133606166798563))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 130307766132901))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 61029808136231) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 57731273498665))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 136904835916005) (leaf 136904835899593)) (.fork (leaf 9150666052579047833768) (leaf 109412288176133265261609002))))) (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104127590605) (leaf 9298240007368016167084)))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))))) (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 1974385))) (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419347177) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956185305)))) (.fork (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224768221) (.fork (leaf 141304224768189) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 69826438225983)))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358985967) (leaf 141304358953199))))) (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 70926620958785) (leaf 141304359002305))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 9482770506747171700960) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3178761) (leaf 3326217)) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3211535)) (.fork (leaf 3326223) (leaf 3375377))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408145) (.fork (leaf 3457297) (leaf 3358995))) (.fork (.fork (leaf 3178773) (leaf 3227925)) (.fork (leaf 3227927) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3162395)) (.fork (leaf 3244315) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845))))) (.fork (.fork (.fork (leaf 3408159) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3178785) (leaf 3211553)) (.fork (leaf 3277089) (leaf 3211559)))) (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3522857)) (.fork (leaf 3375405) (leaf 3391789))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3178809))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))) (.fork (.fork (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3359067)) (.fork (leaf 3490139) (leaf 3539291)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3457387) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138823) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10469212167)))) (.fork (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11677319175)) (.fork (leaf 1695751) (leaf 1695879))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 10201686040)))) (.fork (.fork (.fork (leaf 10470121500) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 1695755)) (.fork (leaf 1695883) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336)))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 85772107743256))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 86871887822876))) (.fork (.fork (leaf 92369446043676) (leaf 95667980976156)) (.fork (leaf 10469629980) (leaf 13892812828))))) (.fork (.fork (.fork (leaf 116558702215196) (.fork (leaf 125354795368476) (leaf 136349911810076))) (.fork (.fork (leaf 138548935098396) (leaf 139648446742556)) (.fork (leaf 92369580261406) (leaf 95668115193886)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 125354929586206))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95668786282536))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 125355600674856) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936)))) (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 14228774996) (leaf 15301640271))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 136353669906516)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 15, 23] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 0 [27, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 61 1 [60, 63, 45] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.upC 62 0 [54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 0 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 1 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 15 0 (by decide)),(m.bitC 15 1 (by decide))⟩,⟨(m.bitC 15 3 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46182978195470,151736094461967,81369497767952,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,50583172648988,59379265671197,332092513292318,340888606314527,464033908625440,464034445496353,94567933251618,367281180872739,376077273894948,393669459939365,19596021798,23354118183,27649085480,55572729898,57720213547,62015180844,57720410157,62015639598,62013018159,178140481753137,160547220000819,195732665831476,230917037920309,477242008440886,442056560644152,477244156055609,459649820430394,512430675628091,477242006474812,512426378563645,398961164933269543421546560,55572860993,58794086466,63089053763,55033827396,58794152005,63089119302,63089512519,63086891080,34536232497912903700554,178141555494987,178141553659980,169343313154125,204529832726606,521224621297744,459650894303313,486039175204946,521223547293779,521223545458772,21745864790,25503961176,29798928474,21206896732,56109797470,59867893856,64162861154,55570829412,208931102888037,490440443531366,543217001664615,204533591281768,490440978436202,244119770468459,244119231500396,525629111111789,543221297156206,512434432610415,525628574109808,543222907768945,525628572143730,525630184984691,521231599505524,552019000922229,525629646016630,31947657335,33021399160,31410196601,31409672314,31408623739,33021464700,31947067517,31946543230,31945494655,33020809344,33020285057,33019236482,26577834115,26576785540,22281818245,66311590022,67385331847,65774129288,65773605001,65772556426,67385397387,66311000204,66310475917,66309427342,67384742031,67384217744,67383169169,60941766802,60940718227,56645750932,302267762492004626020765845,274910391472278,266113224183959,266113223659672,266113222611097,274909317206170,274909316681883,274909315633308,257312835670173,257312834621598,257308539654303,547622564827296,547622564303009,547622563254434,556418657849507,556418657325220,556418656276645,538822176313510,538822175264935,538817880297640,279308438048937,266113761120426,266113760596139,279307900653740,279307900129453,560817778692270,547623101239471,547623100190896,560817239724209,543220758712498,543216463745203,279309511921844,274910928015541,274910927491254,274910926442679,279308974002360,279308972953785,270508584964282,270504289996987,560818852565180,556420268658877,556420268134590,560818314645695,30507002302834934255472677865918658,379611858025047785011482820,3723878398533908715133967536326,33649887875507965694152,295012731564574974149791946,295005647204103767823323344,3367337155829698736959615799505,311907879299243541086212307,23909610725211147210964,2416152790,4026765528,6174249177,10469216474,36780085468,38390698206,40538181856,44833149154,3490025700,4026896614,7248122088,11543089386,37853958380,38390829294,41612054768,45907022066,129756600832243,116561923903732,116561923379445,129756062912758,402469848453367,398071264547064,398071264022777,402469311058170,402469310533883,391704363136410020340699388,391706724319651455163306237,394124871286943072905269503,33945864629959086248192,191337842970881,200133935993090,186939257491715,472847183614212,481643276636421,468448598135046,472846644646151,481642737668360,226526510551305,222127925072138,508035851194635,516831944216844,503637265715469,101210296591,696978714916347683765328088780951430402324,110874169621,26714110299565811962135,379619974628471217820340505,305892768649057683332469019,257527913381994995692802333,276870726549865660946780447,19797899952565706490440786109403426,111947714851,111947911460,102821105957,110876397862,3733767402735228284338795843879,80427868161524523740622294796955423020,295012141304800008190693677,114094936366,29856974723800339790458176694391087,25475964284228668315065503156441394,461828554846805744978694452,494455678061052546466844982,24339961177120204072243441976840504,23041778044314926414897535674814778,3644784427818549221701916823867,113021456700,82956423485,116241895742,1911609144309572047241520648511,102822875456,1911606725867492890238977347906,3050424500902124420003460845893,301056917940763964056211786,24989077512599129068293972283920715,85080409585215455019622469322819801425,5709682305685905030576451060872606052309700946,2416735832577565334771339530579,461828554846805749273661781,278084965896596592349352279,3268312835528038054057002471769,85080896402689045516132031130746425696,113023684962,102284235107,297423793991242605182685541,4149729772638447439435330883943,249915471680825423594669840455506465129,28042366043830084112747,30550979072081988686191,30551231273664879989106,83086161844304760700203810415336296821,478750269027835068952154486,484784271504135513069195640,21012873488846466820699227309609352,102285480330,3819501137640591758,101211738512,13631324266902660613509632785551762,22473206980309387091223429402202522,5069029470687785458204158791332444771475906301884368515570918853054884,308304126367774272855937445,113022505382,27747218134252147839400,3783299521305122794240196153769,308303240906006947791933869,105505984942,1938474340153056681989179226570437772317104,8600633083084023788327799076557234,470277161668759962972721587,67797605706495997883648211980384342455,301058836672367999631790520,301055294375075096216506823,3119739471842978618173023195594,664302963572076130396118206641637491347915,2139382857244862184151906390476,102283776461,3773371812585659403319760785870,680645826161727554313344698854611398824399,348471078423137921349938115633373815902672,35000183943304187874460730561806511134862717569707604647241891066092640679587029445836879019076882912,24015571433298488652639064568369633,233350725533615477018628579,696981374102704108421036125896660724355557,105505788390,3723877189608053071708579172840,102823268841,4169522301286625155102571368939,111948763628,94768894445,301056475002715806500065775,4159633292952730481634523877872,3050424501049752422387882791409,83085593758555565325528826153644724723,102286004725,3773395998924588214412358717942,37192671763905632932344,45676029830417534842284465739242612801151256924665,170815939871504223876787003109460283903]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7265370417211111549628385704826553040924005659027062299894639745184108701313398542364873521091226728793998385289136894700051207894223173428286341313407410049611401089187871650803657628752439276235466797431131176918275817538279035927206517262539944186426146446580583505084708385453306721695618900579373280594759993755588414416137641649133790852479877923585323558480851383988152281083080383830692537667950872067138989288038176013690446849208082308354027878403472954196344249899632255233663817765785248407809846454832747611468938680601019567437400309460633146892551260928505506468022722647513289638640596158739972226110604074193891426425535138131127320136593895821519980989056010671548449192505964384853886867226510992667489679488797483712079836912308131381552525110490615490358573202698149629583916688162565061266245707555080604899352793112917975691152392297958478587969040851582570259888559531818362988587286494434007426720443852532926927837143148832653722853393457868946795442149918691536783690965255451546087654274304090751900371353346051096009874626506444781015930759313132855233829030110739946571508724039474766144428160930861463544548507469501842027763938657840056119292824668877998549820026899700000733843955106291813433273496723495180895224058011555487897809599978659919521760188881949903308538385972150226672780210001655842655106207814466256561149993763042002473310929681157561517261596825424283332416706636359894278774026847073217122248555213336873236355165173012751048144199154046743918787577052160838592789203980428469847475287871632151871230229406833050537164316162045746988778561534059270582991789797249144574936200924199289469181444817320536847470385062048926168273701850232641960324846129631509206048197920271879894601799954692113348540521235071785319993344521026545058855739784994356792352515859290757826842086761083835872527802723444060015742123464338363340952362410106043933677256877572837536723340275993787243240428767565096527665068829458509282317587898000435130686470852990949852835147399951237655882464613418737890744720950789916254062696410298902437859119486823727031792828750685612339856038286413794456732695331666935420463254712734353606270715316238686440229472374795748110900869435570331437670679200127155224863125674817983070205460433755551757519614713559453852420976204954213824882380190036962671379374424003529814549235870601394500241948321723456686690563400701671479634516487272799568519386950499853588984820383754264509079010272914749613408539998502871368720653779025684005414379535526327993297839180680642173337478510249502179772704206100493726952309805039531062636895327239857426037671826453041173001428000096102136025873614794048845547575387770509190195719391603664231468594422663804860840685352239921090053748490293435496594353651746589315783405052270789834089027270645970398166755815484115517808126509487460855297396522021209267969434573264165944185920334836572697006311424911641253114645560117326708821288951875183233164990072932080811721427773361160972961623804220973620680075300194033877331199129406422854976798586003773643711290176592881110181913162787761265446852244217398405786620322838752039646941769750457018791068283862368908877801129277726760388074508455758006818198071282403044996337144224339556846475085545931733358764544606499831993132745023553365373860908239830199155985356045715839931999856642552402586840282787931168505999488044944718640598553897902529230158251433737856830122215789033234893380344235645959116398755333854790740078274057310961233591019849019979513720046318167538401977417770569212592051186095206508927468045895565756062064461996044649470169328407660711055602032955407636344858802938427089613704827819778655993534440703614173004199644022125008560492684161979193246373301048590855324607235527845967274815002602321341921147815148362192100904216214587318722851742565540176435015309167297217188681296436117415387250081741373555518828072940801778229243927229624934525664338518094257416780662731466942310763742556815137684642707413841981641091650540147339099580036412010529029520710855577478673924923325192193597147248406420386345411283873955842)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [111950074371,4129922732009881355041239863812,3793203041324257920268678074885,102284038662,3773381483992414502928971338247,252690291461982438752916127,2416724951802412891149093212848,25475964356764217491936660864537316,82956292837,3525797111177821447951515521781,114095002359,102820713209,2941500292524776632087035253500,295012731672674566863459070,10385831768338971542009828030419712,1881880445346907620353327534849,101211345666,2525695103050705262467712062212,34536232493505190302470,297430878405763610013012743,3050428136091370625695795516168,2436495720376259463441191572240,2466273982050450724810612577041,308303240906033336071000854,37634654943360616010520,114094805860,51627617574844023365574025029456722405377656282381616408859494,3763492480381408740881655829351,3050406367162458202950262494057,3525793483219698919142050632554,25475914766626949163754738743677804,3654553756333927461526159758190,30506001937269466253650626960069488,23041728504950476403144989771961202,696982703330798953933988280747377105998711,30830530399284500837764638853993336,5397395638355251557166957296275062692178432889,301058836456195225305224059,301058836456188620449813372,24989077542822864908519858592584573,70456386216624323759461067773664433025,250276129730064859008013187,2050262054748691116086126285701,23041728506159402222755218484401043,111946929044,372358007887384040822150038,115170382743,461828554846790351815906201,3367340786149004507199608329114,3050356800613450062417428124571,3050356800613450082208637424540,37635916008439206876064,30992789678531565930422283925427151,769333374998318727733098408716196016980083619044692963,769334105749137393184557510544100690493687616945689598,30830530399284500837729454481380351]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6813469632995417947744972410540472650679033074350749982893416692298433859903727376577097348474992817532873274908988128866748790224404047634395992011513113769643355913152898664702053906661355397155188077354390112843895930957378446343776618395623091528790353092449714845598155520190633362385945885656589818640325098229663654848424084494888328902138794968458091059837474532599604656199918776984578157845853323585637324505739956096787152993495756215803567969175562669557836744768449772322324327697476413377934476535583737499241075484216641251563367007466032920901936389228577950285266891097833781657060563583327803155960096875027066284070038562330201496127882140057281489932321305790772777247744619595876269320130656668424011361078405372767621552706269740569655037452088695073526287843965473245989378014560217691165851393954450962169617266170269596721759542007119276000361909129445788021297885112762466864226284802165130597709611405112194340634638453989130011305242829853111860413188258424203003301058046465801442781603175549447176695702085442762520476356299258169789112995211386832010231852523742831985735777470539888800804438473165625911111075222618644968869125275521159379478752605672994207270497498382231797604288151151854685437150394708938674349216911477270383967794533616990262032602574123470039891353597372976867119924056716695241687516057950594128932044416035148884010731654423058345681006641788443273483470875966279269064021282884486000411499485491651294714051428190385853031715045014031306932250889116841210273195010709126609244167445730196813206881601754073187933069898803686520909533913463876605308893128179989277955507514459872727193326667520453233587889848254128250560744890308244687972213831167290988782967099080695929460877348663506761630281220432355712493308761673340815584167528782039582522299816614691831857878651531576885275431978725309044924464802421614732749708163276723127964065116963614424610787703822824294847532931488160576264535582689658695423579285531501263156429326064516205753932523767371845383127493294317366436748716697837365758323762441129995478122146126549314798453186316579231328657178878864426557685261107719284967263787541211276831568280047180344054706709984631298212131056465618102919083055082157810144925858972084108056033897217967290130084008475111723730272041494654673059260284261836628458401848168472129886910359820365454093992651398969584057934465679974951974920253529402725440941739777335721003753796875119548577813513064113616595758354222790664415449541525066285217561447200378608812168353852884321912678638469995685341430645601919540437661735299590927898232358015665940187906666753292502163853832955756301895743439994994313645499040933273595323111358189583634418115799034512600569981997429541500188191534815680655320165364189332199884302296962532939275408896219798747714729556003785990145063766615340033812203306531402507838600067384467367066229783753032501078689014854717401928719667285850817278516372073429363460734593646134943876698228193322282312549960)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30830520495764186554687255288386562,30506011840789780536677421177148454,479948568225676996370371653,24989077512599129068293976579413062,479958604479581744309408840,70457359891139638563532955323616924747,115168023632,696982703006230821012279327862065770959954,3773381483992360453135567295571,25475914766627096899847914417198164,1938453072505124126963317885607733932201046,696982703574227489305465605738508566008921,30830530399284500837764636974945371,84567102558,308312981777792938081490015,461828407164757958756635748,301058836672297609680688229,30506011848043778176258149627237486,22717170333583424789525594194351241,3783299521304960605267365434507,295005647204108173386585228,114097165453,115168154766,2047375332365407694500056957029573159163027,253228318989209752806616308309103350937,2416716485631858346873209001114,195868859424670205243167899,3723878398533908723922275439782,30830530399284500837703066202313895,3723878398533908688737902826665,116242879658,30506011840789780536692826151097515,30830530399284500837764638585558188,3109858930269051490465220039855,28558900489821458297999871284516019,459410555597551108461860020,3763492480676610742045980366013,82955506879,28558900509164714133691705498047719,102283252981,3773352469772257303688145933558,85080734143396498347589266646191609083,2436495720376259463445486867783,696982703574088768684406086027454928885073,115169990004,3773388737842498116878146016629,379621450313938518376617334,769316567105030441176441884978880441226925182220146039,85080409535686973115830726668577969586,9456643091041763798314719185098514220990240181,422939670720153661516365878143448301512879671038620257723037947391]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 49874433192680319743341046552187545210055515279035679938289680047929945783567766838921218366586712041479028175230088417206124745945611085457780332415264569598063490259473511423067817317545644961110151511481599685117368313401694474603342296069435038033715982296968289847712260734621817962066631391647945640480146045109016322441255684630528959084851115852178804775497199509485297908610953985843979711450144283980379535679659831550289070968404931214686398754619988745727902589419097242979577145305283231545555701104697748812339330702065828958471733534080486649673712438892484767509226250289191056509252804040699068882402824477353437177883869737646340642468929940454912789400074882948611720314463709823265031479593886782003856372223179045078731910705913503984880750477938477423115822369492210324826635925393232925164036344508914997713766956094600278362342066442766581795874992257129096390285557736656111031054087066857693525481737491823359904048478874448082338558003379099770164523692122288261071655092972828947448207331354412967069192534426505675764452652858632208689945013991726033424948364818909073743075074069498442231058023873272721485794998676237416737507204313598479748812036839623022811000413966658032004275540156774447206621736020696938131138915206260163657904199425961119214058061545872887305597299860176670189787828684806264375155905284377181971492098907227078395246288075667354123667797985684538650535447001752772512214990712637075708437558650723192814416274632829725514575299083558518444323552281856609738424499602574089292408162192983991046737737298617369197631531043333492382504951011386295264687598787162549192746986814049789367352058590100048788169371475126345567117327633867795072052161325947411358637068445891033120975754889058097420175552031556343801869233332599472743479162197610882083520438545995675995174196773531673100150954265192311625113447036597405591920444094012060741409822570528137737582552813233128517644661095387806882469351814145537957859827575973365961237181547837954464260246279013049288290973699010843084925103789864681029476531558237714986591456155348550493304983339601709422912034783096840221068694789712672005351564496112449028337816984516460188151694580826408297796193851663944644241047019670238475118167191973915201646216926620372716972121271717938283744233367144958172944042927630647970518105417992975663668168184689679528650113003866258422642284249261096179629549908832600548268645645165484381896075171690972720188511436057743438608931559548093467017251271522066556110811687555334707134742709833189611774017364613806256570474583271469939056398360935965032001630580303759173873004537641738199421827166121397624660772611871220728662079023106850272315563732347519614766516745841820157968855122372894130332312941912813471893348870070479229200972725715865380482528420295689270733149907597091302239137413507122707580291473125366946211543691985770736570701829120722293336687751444539611964540915228693027892314540551248653692914534655559224455810086654682739266817268)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [23041728506161468258095874416711183,30506011840789780536692826153063952,85080734083956028483959120700346537490,77103986340849304360926141043612718613,3367345621852282965716307154454,769322779111448076692855900841223024766423262020671027,28883270503974387380156560709916213,3763492480381408725488492254776,3109780340941191465814249510457,3763492480381300654490599134778,16771194969994292354433238649822208073792230972,111947454013,113021064766,3763492480381408776077034001983,36749337333016075900482,33588938105376699823949706722874952,305885979580639835958941257,114094020170,295005647186089369313842763,461828554846790343225611852,30506011840789780320504639868671565,249922448552422044946299815446302037585,1822468994867658184605565195858,29856974723799011120428926998320724,24583548243775866126092999677253211,24015403004543193405155310282774108,3723878399419406482655862363741,372366714822651027402135134,5397335743342004957008384139956039195459458655,23041728506159402222755220095014496,356648170878889568489379427,307104349844871064906372709,34831632655246777521767,25475944477188039748974511996180072,3050424501049698372594478257770,696981373615926283982748220930853237167724,111949289069,2416744296976998214634350712430,3733767407458171298338078070390,489630011036498777707058809,32470161148251430590075,30992789678531565876407674893997692,2080014525801965717620751507369967074842238,454574999821002989960435328,379620269776376397172643458,36602447773617727248004,37192743583977506772614,3783299521304906568672933287559,90623271351309213493333965447812146333396824463069,696981374102783361978372380764608531011295,11330150684376379159741045083753889043728766713,11330150744199752478655369742919093845505611550,11330150744191639039386901565091080081454896928,116241962923,6302364049882344323340862055246193763575704716936555403199,696978714916565614411619260651752140183490,90623271514645414229382320362117625537622405224388,3763492480381354750475570649029,114096773062,3464746467317055124134475535164829088005271556353852224379381087639500,2436495720376259463439580764109,19959772940113096557003625862895567,23909826915584906827729,302267467254038449236809683,29856974733472189105270564448540628,36601258895891119216598,23909718829193849739224,696982702356688631741398027796764844824537,11285538356791257764309948971861605870817875934,232516856104539201121395439065386078532809856239624202083543782963483382290403,168166733777971049906583614693181069287,257528946796050265823352812,30911660040116959194711885888853997,92816594787527549677116549169270900906119419369460,3654553752791684163433583876087,2047279630383669663683713368868730306500600,1047162827299052757491732113705154312315392013045193966434324000723612301433492789696918886397,15603942085788440070923151280062709931527721511946267718908331183699640743371369519103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 573651109040360477595434595828226801819633855483847220367516482428804058036068767519075023071678484172174346379245834039850668475324257926941667111506109499815480160784942045779857821648879147988385325495089071367070299999153617397132679451529349814692832083502180206222284618692930667967043809173143620747605797512845237806572219289354559923091220518707240018044993645228076775506478441017289476611188427220512660337576987560352531181846709611483872865604475608308383183006536654476114248373191087603420140535238605343788265475451689004575470275741103603959903368799187505560273728783403759970577275896943864548059794306560443076985715604206863425856267352003789998951772922111871246289899648776171118796203494748034281915604139502301757991661436697177566261311392637746547497350316041761621409873515035942916558598578699213948346089814410848231365951976726035403770408688288342067509245267807136316097082290016392348795523020614565859480527325472493682159142861496710915585077749776127556761937767977125506092491170649463517112755303394011833269828847589174250980540738393997181396804212902451881725770662801040640496489469134927973884469599216674105091292029493816592176185863093707553821751324150505461356213811451287450016329698820738259716215765768559458931343831298222401314481658054931400962134938037329836304980427433197022117521583619403894612476433356290177516745341606013645356988982668768980481710258382792676515335590625757858854041161668657108733441829770825801104980111153594567686314468338766140252272182252924325432091249581050395766986328191388984057619333094632066463468746502704466052734714852491179755409774372683743796107236151961640313030383938019757512009247324855317178565158492995249426122162594369128784972008639399359381402555500277040183383797570370070462250582388705952897979708463375822325818941095188085752328446720358518727222814412933581503521267439734930672192861035686947350292482978802758121457685346952853993974883148757316917773681377884748109678710602016790297287099210791031350463650628047315355116725945164858743129974736814134424292006798553615482082333583595074539479375279293186230481906841485815499474026444291665609139899088901029882589580822758291289525974828596419643071543493341290077322114723445207631640369093873522512356838544333466910031265886738344795407113941471258164664052049836754571149872189120680905183132750655872831010357002684262331124391735792238087071310212822340382681462551348322643509249225397224940162171440472125826260125690103053145239873455187362844508573074085935588640809440752233528564936622206979305023123106618211111088249540592867541720275410525725135929415252205556809890619766660235272686484685189103888500642668034696152951628174754231914376903734913635523154959672975438409830218891085590163151826221729946479829452924204157950967461642537013788157050766838242670874294005842595526181310499761302344960390016847877087453124782850668808357492358201711540562919544731010003566338368225899225126216456048843155857267826725359868134209169361883786351068678171441644333986293025716763669199164326363448323245345021)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4540129834176256103,696982703574187872805471228387572096931947,23909772878986988361836,32321614270791040505966,3783299521305050712447506159837,31073859817234810200764180098619614,3763492480381300700669818607839,11330150730901793049931643505905690083723745609,37191554706249824999839,37486702611429177891233,6302382017585971396489689383501148073707967393125964421558,470287197922664710911760824,31073919314523892691380247563409850,459410703171527897864083900,3464746467317055124134475535164829088005271532172973964285023123413451,295012731564574974148909517,139587412583430028031591441653138999771243022883278,276870726549887653323348432,2812779908058520244229383789009,22717170333583424789525594193959378,29856974733472189105270563643103699,418007978622503463065526710901159729074751249724790236782420498917,3424321360875548384401129432968784591343085817922535597168277186550264,90623271351309214061271155791334143862180011809273,16771401859676779388405135092969578434005342718,2003734120754977989199006581420115343710719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 660157758533865318722364363795018394861499565942157769352479370032717312333579638111883045758965028900879972572923523089421240015446497795029427114961136298656955273838209767703769409987467182642412581771038623423418551492290577759523342367487354648677424962363986709779831518134987953051710349146861352234942944229416106013610833034857226355054433450800751234873978234120879856947296803856807654408759694222835216328658311708989467252397141829271387149645974545362082719505948165586067313336067339327883254605551160380583187182731891001986784188463396294863154604260418721333775770361407524143177476072244231932722537385805145627243357251531686713291815013572883433313955387768181736987507448012114316572606390734471515202362743365252072867259508002964701003248786176755835850181371336402623825231731108829684216040551258118436874998732163379533624434431313871256286544574636765936697270488496856966339420644016172645804382662225496024721305880001039718655754259405173644400144109063365137164553859717707315303413481681178199128708287337208949159894552500339317754108376086048643932591540795567554556667692261813039294847421225365780356819585242622381759765033819957730679911304584605343157371227390352262324865763677198711209450770007914789911871902970163373672232461970778053703568396005506646483486074340032313680230088373851787091897908500571791806348496129381214926332178993681262242678237873989487009313049605328967249630265376564081446244435508349026752831353366640416722252121591710377017092210843264019986980931078634642492247583465466029119959626484116263982825782493896535638333395568157125887851861734995792407959579872069201443176223651338421173847199494642070440382668672143684336746723101261650945478918985350732181131171835020491193479280401754111908548920599574925575610993871843228799744037187076791895198583109245857920454130327465632638793151376580702234918809024412356262052125759479913508132675144797835145352751629547773489533639831082397449859161329636205940442859065382829823304931652076353835542469842297250183645916282536207763261596346087866699442756425257271608499000321144880030742538630403260503404719355454111882384003435071967243006607092997740087587778045098417805761514281919469214993645251322076952701092095880446187301808591835599229733010669038681703787846898587339488128628988287692188973831025413140561333669909275332282028697025258020914330754736481114166886609442407606108024426060447434869621658514291316658216812357765266421196624868335273701449416329700012990829280180916334323929018304189698184423057867108688687066886546981592591135237610750846473307597964857198955654490867459423040951162919423173212992328177080184921772198057069784836524140801368243372234784957925695313102428363764948593627007038870008376141977995413563525350327030805973393699279487073086906061280517813855387507229242791301584183869506087531729654)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30506011840789780536690616122514011,10385831803405642649062245852813937,1911609144309572045044376443506,304684728561435138729614147,3464762923568592079968879200433685446149673098313374354658980823210820,422941679662461129174934259229872292610664845125643648194175212435,422945697007586747542645113239145764982583881171559098444798139284,3464771153100419091149797223402175936065362351609307468118110235958165,3464771153100419091147603588261863653122116518132532692385163459861398,422940876193427025596881836161217279239524303814088257225734134680,422942884865967385019773881045252801089987115548774513700251278233,3464762924171316467169030493469177677452858992337851438360749107747738,422945697007586747543581782651104205336925085289377931403516615579,3464731657776627792386637156795852446442579490199919275501398617660316,391706724409732243803741085,3464762923568592079976187020847116263965174308628523376020064187095967,3763492480381408751883483224993,3464771152899183913952167795495076044936640003586446371818098507815911,30108185147923100736488,32174472685761461820393,33945143970446965808106,34535655962384952007659,29517817271173190392812,29517817253581004348397,31436639013189729229806,336094070185619924984601583,319167042135229309839875056,355439244482743809409620977,372364058473490014717516786,379621450313938522672110579,297423793973223807016082421,2971186666981249111185874328566,1267801729533547841065361480695,3723878398533908715125376588792,3763492480381408787059264887801,3109856503562975099229216087035,30911660032861337989466484223646716,236630168396478300677392952305434893309,454574852247050402700893183]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 894850136383454396529775736716873424719581388595025486153319257992711285886569191446105117444125035643207051855313964243524556706601280608582445300646472990666864126566815743406249079502936045633680666550502369604964578273503474629503533941594161442019939390819372284666912206556640027831313532954917027748527354100384373584772510517112716353048233416394141073509779218047858508504604066062962186940335857257347365216128965720842141637655376787873152793951428694130504013966329097699149187053020297603015412080024589365663712106349992090364095782362075529739147261948994863223147651122135651042127889146091355289592723553786591833798338426583599260136515791978955841379421091133660543312775462291188034793522033540226818613794428018239146613903889263100602131195581907983847324901891751295253566838240965953017842499456455806860898064649135032956693375488710242397412916432927065750988073583197943706266654507351693342078004308732678333720144496833681793178026111567578857056832217811822584654501310777977314765822729008606039760461972227361836788006863237018636960657278575093570026864203606178409124900992094319371333986338851464536299517198569698102677047055443265329277254911715924043158499835021583635804964243860982481073640497711641413893634727069546000850169928682082722005323267303872583346692153011536154380712781051503718886802362258282404102231641459609810422927934766311970647002941249841197578643793326221145884488551723245903150221991410229657696173539156744046300760797696435228368442108424954637853473280113613313882577032027023834468353394458782030299498419549329528634530701962666837102945068259045064657730268722381412741224080526138650621609654410633835939753016046804510217937248204121678236803921488734955909499657296143764675542321423171185104163310189417986603295076783604315885268446801181222863047975948735985749291582872422618962085500897899378364910196198076400849748054016226669106438348189500484830604167823713777643368668160686094895561721120328012665572683663458010177290467226079063527096101008470510039736593756735649180120216135235687984240255558653297552726660080188357093748531301701491574334709548271181327306487658886047766577362279195809872682592594546062721065539007299301765326612805970292056302762081426603622038118044654331820532034290483482423133593305097721125628071460775140826105073773825344075535398589843119978459032277529653447987434017058543954234271609960064608022393674914135314192412194202146812801808105162377044482750336798089307273708356753726940323592004077550775191259440499404332032027128073482900613205346177330223206453023075911793081187971942401156267397959322624427790357180854420193403454741817333605480011527047128448482793919635728890907625246738994476842350744570771405431745977432168061612732975752019268195820494147286987394749778938891749789168265487682039306677977884775830537649921554539879155159978829781387479966749571304992353359735952641523889108628688182982077020619297204168435560066975486)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10385831787687244639828752843971590,493256788495342665231178759,493257378863210619048631304,4278468278593876283036271451145,4090253029095270880087980481547,4090301392622498481251604569101,115168222224,4248757717651027156438692469778,113023032339,475112864947218479671548949,475123491568991181428038679,106578025496,106579532825,109798792218,422941679662461129174934259229872292610675725458020179856747568157,422941679662461129174934259229872292610658800496545575048301681694,422941679662461129174934259229872292680011247990378006913670880287,422941679662461129174934259229872292610670889754741721340048743456,422941679662461129174934259229872292610661218348184804306651094049,3464771151894847711125759908033704741803468760426882471354867949935650,30255578934535570725924,34682797512225863113765,4863988760683453480,51628377713585477114571987018450544786488259665744819190668334,51628377713585477114571987018288166667415274905846850864454708,454574852247070182097591350,2505885652097600298778958634039,24795342688717003562045,454588134028921648417872959,454590496815459948310568000,15603912434870417850074006688097920107333284017201372559898888099442160338796440624198,308312981777792936201657415,3763492480381300689674971225160,37192960029468036308042,232514647330000680021370088059052720435713887637475269745156535917809541487692,696973397598874853089400212353379520748621,85080896313483610685307660605618068559,2416739461273719753907621895250,1881891329073773311748234583124,2436525944407211570107343936597,85080896313483610685307660605617282138,85080896313483610685307660606423374939,411048357058066173695499357,277154422952952319775224271699651992673,373576969906822835255123042,37191446432920582397028,2047364697973484414159784232609026472025195,77103986340849304360926145442464537708,102285614193,212794558696989165732797554,3723878398533656513547049147507,24339961177118137820708011818654842,71783180135054858235495241966531976318,422939670229692228522707560244609444141852388189391697455604997248,29856974723800044570495395517996164,4159633292952730481638818847880,20121962882626636896455767027883146,3464721782740194411173866033996691073534761020601816216499939968457869,36601637270827585772687,2971262829455368706821523381392,23041728506159402222755218484010129,82955902099,24795162489736195120276,33649887725956128480409,305890702469599640033041563,3060328028448395935792596393117,3793181271361012626553894804638,2357271184491735884367112215711,307098446130145141824724128,3109858921414632362678089489569,3050424501049698372588841573540,4040787420632753455921579236529,1125473186273193690495435806302118689965776031868656821,295012731672674566862412983,295010370201160965587344570,299849025210844260129283260,37487080986365644446910,24096770406033785638477357816880339,696978714185903634628921937929201616297172,51628941764737447414347133676368339432507829300799733006507222,34831632655242214120664,3109856503562993133419739552991,1904761801062291294081046012658488866208494357488189513468217722962601346231344354,295009779833293012843764963,3763492480381156550297638575332,37192905966481298562278,76513058023,232516414446671508300786027846741665091859281175906722290340234952689489190121,259947093583189105867267307,24015403004543931401038843736169708,2357324384901914691888170343662,3050424501049752422387882269935,29856964820279730287453196325002484,24339961175909212001093382643948789,301058541308287839143501047,36602375944750834130170,461828407020607583086943485,3050424501049698372593137065216,24988522910625383073479552463052033,24989077562165678022353925388410114,80427868191265314913304215336900893959,3423140386208718090,1238086335987229873867779775757,304672624974996893535739150,3763488853161210035830299434259,85080571794990405781694210867874372888,17525824341162468728607610947968290,261155133526676654541413668,222466703393909317098970406,2386999880797222384549306309928,233349840089919731243097385,3464771153100419091147603588261863652635328784124578319168230236003626,24340010752750362402902629859859756,24339485793635942417321298967960877,36602447894566155885872,295009779797257610433043762,3050435381382074904257051630901,696981374102783336583550101968689448754487,36749391391605303516472,422945697007586746081143475908242846759090798900890379761304902969,28558900518836120726619945607929146,7367990149743353147,3464721778521638736054731374955134663945695438029489855709247159311677,422939670229692228522306076044327231602013116681713235880622038334,3050387024349290319090063023425,3050387024349290319090063154499,23041778062448813709110373809429828,23041728506159402168703226862935366,479958309151519384916860231,422944692891991435252262511474713586588595370666450338260261707083,28383405307589790582746148260913252350888893301747699429165252174302059853,2099763938661282206735015779663,29856974740725743968868964479966545,204721719942978109096801023504969801045,67797524626382444011397843746247810394,3367337155682124784364033809756,459410703171492704633396574,3723878398533818623342425709919,34978125583382422363489,27585225986602111447124855753579875,34387757689040325975396,307088411101201899805121893,6302382002603081875930549096472895885031585395640630681010,4549842084271745955562990895324377148685491635,478752777568851908727479733,2416692306082340262380816702902,1260165177169609706096111527340017896493736958324055483,13630789516704225927292148277976509,4090301392622498481252409875902,25475914801685945668672159140978112,253908023169185270478725872963636600258,85080734004727865674042408792043953603,37634835091749663350218,33797822254624552361421,276871759909884328860097998,85080734083975374691255843334925360591,3464771153100419079174982175247106946954141453276922150276397052370384,3050430544645670673623737474515,37192960029470452227541,3060255481682175350000681491926,33649113238778796219863,37340443892473248226776,47815762257045511871961,459410703171512495842434522,276876482798848542256012763,3464759633764803591346394341036284804483799689166414504446481996881372,151133585935835589569191389,459410555597586292834475486,372357417537512892522470879,459410703171527889005485538,513811036672437910421020131,251485055405562098671164900,3525789856442185959491767672293,2436495720228649453464509324774,1238086335987392001253194374631,1267801730861713414372449492456,3525804362961725590651708677609,2446459694656197445091262078442,3050430545678850488933465333227,3525793483957514632296224038380,3050430545678742395942117088749,232516303910895109898912665300182746760325808406055903372746802932985298853358,3050387024349236258299932614127,4090256657200985369275139726833,33831970449157917228006705197620722,10385792185696870026159227760057843,23041778062452503310179474363817460,10385792185695836269885367168310774,85080896363065285472934564519535353335,85080734083962073113039159651401113080,232516304045701425855496852837449250844925738975994698683403127166312144870905,83085512351595613066579389929799949818,128617809089700860333219428829049656055407378111999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 104017837368796674417742033966625751671914354613130521699082334700445438625917090309651252296210808024873620335825983057381967356792724795976812566040989966374016178288453750248890816001356735139531753989418726494659513945286932984107070357883797446415605962216133367724654244850687229723521776734388395866775825922646080086506671632317401477658836884175273493397808899415704922570266873580029511256332266350316457184865656916992907716453246652981910945588890178811017061790496278306261356959799393214553717808992511279218703108726594309783086526611432041965478812720811193971683612509628442533225980799861018037748077688145658035666231723266996946147673856173487624397444372278223008616579216192565968416437522421305573381663136232028528570088651336020434259349161898143083433337362520687126882233883772438776316395488560627249227514296707939901035677874896471433336677000086559477007811742593553566083597289141003514332734853118142864254634400275984829627175057148624289970417940607195020997848102094687457906429335591482539796924076197842729399458007344227547964249512338692438209205672014865624805624049325682637397521393313917768287803448426332567220021107282476227839577719885745939629822217900922881813402387420367069662181348066035462258539058848782331930633588958298508774766204772300431808328286702762065717738721313733736811006997894021163014465178211624396677624656110261807528642328035165273829335294466954172797561914865898998540547169789951795732682879312714261814031274539216856964945592137432061116138020211372438081080994704157258558982913367795367003861063401859911649416722455845608537098588941212238159695104158188800023579540414935856494422458826526123752501992941224783086786057340120688859368679217868975268091380409096763555653228154878603323169337214018613401930093714294590486267905021183622647886369057881785303903959349602853623219146156509307617735501348446093517941243625110402277676253973570047916920956961231019201825222332841876369291659191531598126640120945207209545470885120412195233116020730788417008964988214102518267076348311463484075913824840104221504664772918755745975181357784536961139470160916307186995629277127608770779354211727837582915158774618230246877323820727699811614679689699001278203255972351818243400774184763424199940426041286850383696030667848103100553150609417501664860340753077423549698478590827506858158289964867431940586994129775718119754676125453746272369427635648358969413554430022324370671958568537215782788261922109310097784083797398109212993895509448567675283063905822208869185605990766652832722221825798699243510120699534025525003553049543776733002096695921715860989400706307556784664013171697299330456345200168860494940116755713804353058389748225418775202714726148218662577466554677404044948792698629144979110390114402668321278955613633878527476959250530152324951211560079975697132055701044505637151267174990776051420518199007721450080764594376328295725423985083315845124113728067446199964354011836693982608963927694379767028606568483286114051610108811259674338918630999155905310732716600453824315113771275496900146517021108027009178945138096434689446013079718186297347851855141557009797667035006670944930516965063631880618259660310223345036624603356225097641579548157092290892711390161815312864326525768636893704605463981550940855291590356634266388380389771441056140958368615787506557865359011935134251019068180080207801075441397541522338477657672993327824731093703758418592298533210654767852891707149744079087258363311786506767166966784997814119979501687427433972980956157885300322373000843123886227053136058566538872243989365017960732088404628633222643538575094051459798073424089971803035342859085698727829789932000221128704360303826764931287912210190112945173532270034768120185464348851202090708224171484876325755494257339487606926629250)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1904778085208317735719803658312853458015275501448727091854257609748832376919072260,3783299521305122785448399150597,696978714916070380360382073191302124805639,28485195987986680094216,24340129601038615233457584094715404,1257898212318209692665838444048,249913362864872139486688504369450327570,430393531643407235837730325,1822466577016127052733388955161,20690424970430247865226499149569572,268410017024282097609383463,232515309897620347811339123125073131305423588385290101243061396815329266933291,1101550599175946048341196394358428996023211274939145774,23041778062448813961316353404706362,3050356800170584100455439965833,28383418779332989214306910293330320167246846437429196609519272718700551853,3763488851832612035582506213039,10304424795087642664599623622663861,24339485790008722218605243905121974,24502408684908899866776931010027192,232516303910898401510629074309388410026926707735001844790304192761259309309625,631635859755516942799583328910709858901690,2525631029834655677144770387644,37488251812312496774846,307100808070002313457344192,24502408684908899884795727566806721,84416120086088964778120943507185508044,461842574390338157274930893,232516304045699780551806847027984071625717990920413293494087937769156380106447,10385851605610567035968202602880721,3050424501049698372592063323859,257529684737870812538511060,279811905220486822755186775288039218902,380830377106427428381630167,459410260377623521054334712,15603905025986178952498518945070437674448764952611628163835952398305881216936752619270,31073909396492041102154636983475975,2614665985904472213940546445066,301050571432061099081244428,29856974723800339592247008747101972,85080409446566170472139975737039691542,3723878398533872686337485446936,3109815400085126236027799543577,3050387024349236269293706845980,2773169452988929417928004312864,232516303910895109496932951955741282403808773315274665869869431972387865665314,29856974723800044570451415052754723,1812555803146926324958976581412,3050356800613450073412544405288,2290136866876194443031244475826326857908158835854366406060528698809239815338532663,10304583293725074879822016734469944,295010370147117773816504122,340167644717505650714676369737849210434594142871600206219611656011858921529148,28383405307589187858370926577352007715278411999528769175316913232840924990,3723878398533530359980925165375,233349692191672781339008834,3783299521305104727055732285252,2436499347153718307328715693893,2822606057120726298712267988807,51627617520941647784274823331215647289365329702010364377571145,143603999501696869825544204910599266566298249862986,142142497864365966907340520077882983546642317320011,146527002776358675661951574576031832605610114948940,149084630641687755769273533223182653745018822893389,144700125729695047014662478725033804686051025264462,143603999501696869826009715100496592421309075857231,149450006051020481498358944241464398644921980034896,46493628062744094930209415914755019073890495493998827889486842275970621268,51627617520941647962702562991268091036971158584856045611523925,4745373546861244199748238401882985759053981629717636625359911679893334,51627617520941647962767905181896370510292680925378312809946967,51627617520941647784269382136901808319746059445034490762764120,651682883319634162473505079368949869107900393940697169506736185177,295006385145924310243319642,24015492194255641885658020816920411,305886717522460378378936156,422933442731553978648779352720678113764815341887487315424089153374,10385851610443909113157687534591846,37486108081297682374505,3723877189608089100496201883498,297429254335577019732664174,2466273990020326920764349259631,411052931922660649335398259,1822468994720084232015351914357,10385792160306032874743317551554423,145065501139027772743747889743315549610147464814459,2456330563051509231603507011452,18012919148377662056769283984924541,27156904261108635737983,37193103907133143949185,75109576449606548619117637523169550210,3763492480381300654490329718663,1916611200999409928014089363216950677479307,1208826539343171935518875293334841816457100,10142324030199653918863712181591956,696973397598874853084086703286658026479511,29856974723800044570495393638948760,9024387426292149115675112204876121785485342576423749033882,149084630641687756742997581853674325507421171523488,579274657343784501690655370805927760746330578144090486994442526627,3763488853161210035821440049060,37635645818847963881381,3763492480381408787072150282150,22717170333583424789534391629160359,36601366995456180789172,1904750941246696305592137586365395106625668298434140550617303600967696118023888825,1663987281216199845507476791227,203122561970316361427984317,304674101705382885290844095,10304662541230549940045854631141313,296214868171627981108355010,85080734143402544896157597950016790467,10385831793732464303987615941828548,3525793483219698919139366248390,30830530399284500387288126004830155,422944692671219279320666115386683141027413002803373547895991476182,232514868293735083725363885937187898608475402137334165584384813205142094913495,422939670229692228522573717659799404393868396037321906418861121506,422944692671219279320666077273064203888627721096061804947531276268,3050424501049752415786249101293,15416453767772203485967539201744881,2307781390870665064049204207602,30992789678531565876379096182628339,422945697179229243102970041101632446264035443443835929899891597300,249913362488538367544040993772942073846,297423793973223808626892791,15603793845676536854957719914255730034358619303428590147213735166701545113703989813241,127825672018213121363893661291555076022541946118880630351382812019625104732976775693770746,186766351242962945871931991230641741822,307090182042852111565070335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 128795584334307166928823686684919484252501369839237253686985791393748360216723140934121844195018940035291465770800425767758251520567321838988038852835516085018942521287674171524859600125915397760155243861114419231645495745525625883317814409243190461546322442421639768170300031371867059388687765750650900190759351022972544125595854947928085294700067355964411487185715189158383808803608387876172674249233087313704485492418090556599886644498747588682228183020731064408381371429435863270270850984014618929198391209760937224337445118431465648577877446889767279323992411084792440149858410806522886204178808864476410314438194460696210750742861004325614949948686951411327638803843410562360335273450145655172120893124580890389074904636350618006952571689859738464649353973421386299607732597473630218347918225782870704548555631783928370322621979165816028185180093776239695805452427861619450344965559383912635265750449988132851803986265890232197048787345437502770684159823491962140256003411873097323169923746934810289963956023729776563720211619515762079878459446699524982672914586855393899670539545255887124335846882657600648347704035260833895083237431239222857654906651454759712133461507620281162459451276087789715791306753323968783740567958593635082532868654893734279849728866829960413492281847521494687658080746473639210676995619838820397848813282534717592149912231341452673593338627616369805062512996152785764264372904262923496887514779499805650904856758405110175674295097175467044123616796016635034900196235813616623436023334348854895326846502051755085948104845863937549173199932232395726175991037173472666819012821480932545660919735443762740614125060592183060695794155858094167827965780123907469642476328981361281024609141087768651520586439471723157262242614930599803882804800894893323143746602736151309507442499041131180904240741196351975888087723558958696368175789455264814608660988123080367512024622150262315748208361908563306856446823170451075594629815794134515371680309460446781502689157253846157140797604812608332511248683731877756491883316777155808879986477690866864277344443219895109994976012890843858907352815176716028863144327505982079777897014900395467853145776468072221184231888592779000786699197174972289469326937073019699779178476957294917002981008481107363847521101772194540650640173415519721624999999256358631057213086251509518665502150949923518786850421202090413135466174224397216161032942984348280498425473865207747696994375364560614147791092677396895514658939495143368401014979716722055920440642724672549909092838311831888839882243637292639192188376272888051780592740532711878116847126728757323563925973549397870173990502925191569491288730419941358164958481887959291947145217341125593797231656993199393323307972680690719115282346366904183514632114018241249189835727183065854446500363012208258711986382098923340069598178725861391592658672636710696975288367545590387333093972592806319494675739287639742380828334371158221930757719459537006605050690134340794406519543194195372322340340928678008532216676097943512048346367162589369793311382271035742950490282402641553112763256475980019355178164894103485657336279518228153380604082694685910832298981727160845359992600284255916817721301465273099755734023853887955890112456192557726943564123823718414748850555434553923979093824614533410717935691390743691256074861943275856249165907890616042298039570659596609312008406247229812915233597186129552847058005087492584766847648108564136592262)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [127826036350166137356446140403400937915902628689282380780109362421297843699932595561603077,233350430385732287898361864,459410260377588336681721865,37339687186570310459402,28485069849815329579019,372356974671531139325009932,461828407164722774384025613,454574852247034997724979214,2812717047605735539791866273807,1257864354426267012416873898000,1257893374253856096694876151825,2198842669479695075289219244050,1881891329073755308344841183251,10385831787685474004658636735684628,28383337874811424498985840443954948069457641917408141219616300180125949973,10385792168770284481455795869622294,51627617520941647784274823330160902559181560288999916433612823,22798626846204369433636498041348120,85080409446521439331226377345578442777,85080409535653122159773757137777598490,3464762924773967288592890075602654068886984932032964485366530755174430,34125698609295404598582453665529591706677532293713774867278193934685380644,10884026937243897532069148304969246812118622252,232514647329971055917313618085149457224313691573361383854648826498392329199663,252570520227581842450142085788028739636,203122561970175622865887286,252573927672391626644214891879224483899,307091953344616541686767677,307090182457185464495022143,232515309897620347811339123125073443559414505514343616561854867134523737808961,1267801731894731082500184088649,1388478348545416315093766335921755145412684,301051014171944261736046671,3464721778521687784896986621825988053311053138267058012655746601623632,3109852884902137712962876285009,1904759990927122890074633159353546911566260460137772869040439298331899877062516821,85080409486188720408187519901994623063,1285060426521840917223159052494453521686621,164844231250270890557362369942523748448,3723878398533872721526152503394,210377887775294474031669406,1101550599175946048341196533011340173444645951165178017,109625290537870519554120621264927326246374191571203,422942282264152890835252764325937764461396457215387935892221370763,307100955878227854523048333,180784176036588914836150370941794525583,22068380863840977474162800867189138,232516635248652812814239598741114220331119331179865591478004922592182471664024,276871759909884330202276249,10385851615281973592885236000530842,3464771153100419100127069648022931182565556130341375565151213003907483,1990845768713845480738013847964,299839284158931855453135267,307103759549111285078335910,10884026937243897532080031589239174628882162089,1633520199123306331118417711727943976362471,1633520203991203492749241836497716188193258,259947093583189105867465195,24339961226686310358480019850043886,20122418451814796624212279523320303,251482546468226288100483569,162184396411408589521477348556355543540,28383378321312438357813952194835320669621674984322173650863709634342330869,127825671869996532821285222145448052268531822925556215446514849197389440759439851854930422,15603942059550318759637023502491036026731096967280809470578038019852085841026629411320,151546921076557315087465407751392010745,307098446670588099741786619,575681117764186833821124751464581679372396244471327221702063894532645050837468017870310788651914920108543]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3906180712220407211010066365819162839461871073631009992828387741441864138845033192781235977448676304484274853569334126066629815031751798798646873803742708730910035909972289483161271083424506120603333598493433012872565267320044316174943232709519249327250784271026364706242170734150442380293056107349234043973402279529310956590479424474922186374047956204133898732968468627805413672574561927813356405364153681481204436141241778257816146107079034244201609179465709755318261244731234071515318566056696468672319316869515643959325395013739983371167901443632392657902248502317609837070100828670403047575093101932651546118567529040309696322530197767708080518506183649593539400688986746851906633460851788131568002909991642671373975921430151719933605446540512574588605705062438193875487869125975652983993313197392731073605982370911787030547171820268443018028872942281931972882952966464508949669246566089333690155386453958491549957588925832933118562996689444723223557673302833726931641109896089914299217259113456880571132900234065808028598631420878767871580752437440537773526246033847487861938445471155261345513670967290451057999537911314845694550558701934763991226068506489106001283769398777190123188415255313585163919217375552991667720876026382371261240231898892806566968428872644981859627823612394219168226942381338450056042155370994331750971617885877143860744283773228574756665873152250451263027546826376674515920157553483511193107828258293535685775677902273537402828822099207680584269714795480459278523926130125182945377796042310946416418664190230032628097040006882426754765621924337223234239177968009318374933533213189637121073225981206024488708690134958695487884634760813393057987417368877507449043163456621843466017417841416485681057949449022073831718578738146492329713966483673049636968131657035288936346874471377165587031863627113859895638286778581583650637558498959643840651163134688134474870601893979483041940546087044458628954048769802564839302800720695139748503914754599489114573954104728275441602148977283061373248916836139528557812863423616036373426889966290883309790031982141428132682368565094939283020612827072350097163558211957832098342266172826996248861899309203856225306109156067741409134070269840469123532401541177066013726940508623493052817216806201395952779886912213424953131882023740618941592956288354025415361912677912359149789371661052768796384150579496013111175284076935640275781685633468954358068698382481428996788450241439973614414930135320688682254181316455047214009832249838666180529687665624202021101319372311944151142243810410049073647331351477651221552680379769406119559050434096247471536951977812761753988609707094060082048619505390297652253765069133052743769528350337697395538242332856131445083061171749029637060590657550467095239713766112155720203049355685306909053867796027118679741426132504079478700570128821637971210108786416248502524533852234575491758388508616623537663819568940175751297364754588101961160047664578152678150480013858873569454921383260706301985305828531183685473255787070825814534332581834880421574976151787996591282709163429356348968592199904660754)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [232514868253286929974377839605213731736357932406150881869421639035281126892039,1383011230634300873599933256433863247077901,307090182313070274271420942,24340010752750362258767647353643537,24795018356953785475603,15416473547005324375427447540621922,83085918475215905487503445102160290421,6302199404411822173951828746732430573008475555604727997047,1633459053337307130632313672755459929154169,24340010752750362510993420037792379,2416744297419774144175472288380,28383337879748340028158953136993365601475334350838759160128197231541396095,1911609144309572045044108010117,275659882034625199570985633,51628377713585477114539313929537587339645255042367993717105315,1257898212318335824243342090916,85080896363065285325252525538802049701,307104349142298525774684840,422944693063630928156046240847305151995924280666551226710313313002,2080014525801965701908995551081076813112044,33831970415302090834243164547097328,23041778061239888141703923252994811,45941488355000849827232594377401675650811456616360144839210836998570418947,691534197289249229637114900060025834218255,307091952876231185323959064,15603934670570495847761677764934573286299462545849135458949301337135103403232347988838,256317068992699177124930408,1904772657454067336656475203737743582242287486915565342729033422508146656149939062,422942884865919487956606157901918610894513883000321758652290999212,304674101705382902470845358,422942884865919487956606125234811386484421390516359445202542699488,28383391779887985631391180139859835207968727445544767134641549446363915246,1388516896968808365846971919086901710824433,3464721778521638739053368206880586751114626268982700958212045321708540,615294993847465841229754988740104860247039]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 43095893055670391117151629555523190627307150884180440020992108942877759123289474543232212203231833532504308753498235572117969269522266874856703070883887059918042498926027922351158719013202350653268184512847635311373943261160850983250127312997809599467489290338397741153891880806538467229036263463139132357902200120418858802445220901790811653958514168178619554473328636107662303628728892975418428141313509769162928498383267753747927013007225391519236560069912963605647645996794427421744076527782224766874993281817055893285120810005253378024883343687969352663541295380171515242405377671363173704407653408406080755368399671509665781192746167193398684945862243600743430201082338399921184708386004613160716759756527395835737415283564370553125190606720007624996342233000507758607592590022829094198321868745204143828390198855734817593934902510645680516963460635181782827399712494953618787032475189408270874732403699655604857188775671215199749503721354039353783685157530502444225502469077496081526890217976955214447264126047693760600232390276810904678589997915237700763333604328176766820597843187265960556738698984097563235457741465728584193000528580341631317193202164873621018922091287537743738634017846437046409749582521824586598616457531356735767146208661742033219205405736814970683039512429280991976364076151802663541068816755173753460612811912798106081145276651665618364564181921718104959728888306946652673357952265203009918235979546901381859504411543145439705241582115591329929847430008934339475384132064438185923387316804914623507193634373664289522507340258513766020195916123702898653839976883427657347272741435018207483075486824871662247050356243462536835809071921006040314443929384422787280785176890262846568355884073913369591101582574211107856904383741120872067962121968583232805721581675082761582397706526095716380736021266850277165097842199672471718146374087418331421189528768129726958784625403426501432517856148158609663120675489360090394175724203230224870214664995204364866365286632224854682836104963252519402376554325437388592417771265720075935927952355388748545674948325048493590355591603484909930901592803889983449332533600057942671064032630897010679721318766965530029062496236863140527170432051277421172233659664990030978818183219227807785435724864050972968668961590488887736115361192393007589068678416112218084850600080336005240824098821585849970377302467493391214442729234850689075005880590572114441870510187238582138439431056654241340246117492908557357825590244340334034966934099415690666695540752984488907574836887584297021458892045357647071784901446231890602002884201700288317136581031971507309137514868181606034011872627507746597969602514426837715697664627410584839201410164270118269700340759663468344316757705151240341784753733538317403708391467262865820166855980094679119409625111388559739761518708911138192264360335158988732542925974867784893495933018465663245775670361984348887146763229318053558444535871345)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302292201365414686833412344914241757574836753636661830760,301058836564314606005331050,24340010715273661994849125444527212,25070088303933818263084100803044461,10421538441719040612388050029858603770456521618486660834419,37488323869906534704244,10385831787681637027841510403777653,3723878398533872699523302990966,23041728506160583048569716004267129,898017131905344045418068677624732046513154494282474622,28383216540236858863688857803309052232744915134885781852475679792522765439,3763492480381246631096749008004,167502525319324692124102191981284435079,297423793991242609478182024,3723878398533818643129607955594,31731822944967077962892,10385831803403870842890248682513553,11749085873265673355720572600725993429327619080085596577775398440539703608687656004486283265877141,29856974723799454148540266781779095,2971186667128732985183248458905,2060165573882382726713707865250,9219876341950002712525980674395161955936046458482236531880,34092609801453159195817,1904778085208263815826469357033264123985101460857989562503667442336671531407942827,279290349400862145136534701,301058541002038669656859822,696981373615817339209939120385329359103152,41966082459249485085664188690023585278293124539336949019396847006229079222,295012731564574960190137528,33832327020622881016240913838122169,3723869934872201469844639753402,379621450331966111025308862,34156647478486546852604745595626687,422945496140241408815803913590318665283791340974839033833866044769,2416744297419774144179230385506,92812847848550838762295023459019983133820537185637,1257893376615039338133457249639,236623192436021264718125644604373083498,10421547426300356104113739687011112893806384953331968779627,2693854246192123169167184012655,10385831774383895787981550281205142,769322778486989097513844250622492162087352137016386998,459410260233473144847771063,56375537992777484182972,6302199411722452933222496259314402972101069680721490519521,51627617580830700116622018980039167229018220892698241125492219,84415795379303130711785502350387226111]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1148859989418170347120673528097854718287529940278683488127664402784611803045446506030227140092513696009906791447297326193188756754052698195278907230236252459001133412110038470716975938441944215987037200693759040349855288846999041545551946699701600470531948899533872066866604628594502110572370014777397380418502850169451430586590906582592582660388113739031208632202029042110203239506298568670598739970728141005147868150868717645949626331426089247547171469931383568447254090458841264439971198702692333082976416540209469342010889309997052067029896230788998461342833474034118931331988218726416286596409163331555066706831357374408348261124515253824876920100815855621750835891034665617513998569945089034803690082301920410965992771434821231901174705338481838255813613756094321156789353081209474293009800998562076125269871353790192665679662041286789074986012969312563748056830164075423572637260621000903449062001322628808159725157813969701060729362786744500639308522741747606438811688582069443167574800992527896672348057271458593129894414985742429486987304287624504197957235969624273260994874606889609428122921266152321809171101949095903604263148764518450444551311008913754639784922023006536850622295906762347380554407646171611524984110099511654487282672960614719677827614042166120417367281754965306240264277422525573706162341672943687545203254308731466965145418783139696866883028051781534780481297212757469249617391473638210355490203851813155889278869719239071149464087481051114468305028941699260496347887167509600798067837105300691713433247278439769584374170988727810044518036960565509072200922125899208493818985263052185153022977809144281803705803206863382522304164595348595319598187955268497594003178703197988469899592893473331372762332473357652199784502840732529908938931822729495932619299771172787122486466410962124056886784725323517787067172002624797440098145021049911378367721460842946963831317978814732574349582211480327135128889116276172238431739550992555998211752201649820921619302562671783974744773566742109244256813082805612614953740459311320716920829455460960970549589559534821281683527320039170986705238690400256726747814654200419014877030693061021977256061122343583112458503260857953913638697462208528122631407789355275160867185003247635569387916386380907446047114949694415416383608727220454595942908822322035428854948944984510241504743977239261868347674327001201305188729187972247470562800356500851030497275443648417129761593581419546812157052783409451051889180700758671305096658910470438466597039935093094858930751584498489325237919736028658233630670562311052174141284988952062905161774375616594255053340409489634128310844794078446304169245923545243571872263069954975176512860576777334838670092119761147241128675829122305456048361275471201393445003276908620598754051476616780048023665123710620728429651291322375838850442672588987215057862173320068976902836608521386190426370064298708894552248896775525709706702023394159102309306119315581226777986885940782781783557522403128124485799464)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [372367009952535209028396556,769322778486989097513844250622492162447653303494288998,30107896884559181424231,217631442927400348351374953,34535655960183509001834,304677201370999989695063659,646734919404947560044017428056970955200061781264680087107414402673,640152901175662735875397551326741553180130837802145767654019966578,659898955863517208381257181517429759239923668189748726014203274867,673062992322086856718496934977888563279785555114817364920992147060,653316937634232384212637304787200357219992724727214406563762185847,2466273990020272877568820815484,28383000809649264525760357229461854491597996463170395758818211926449989439,671417487764765650676341965795331212824366364872171231166302955328,653316937634232384212637304787200357269556270350201852669468256065,666480974092802032549877058247659161309418157275270491576257128259,671417487764765650676341965795331212863980446719671267915818510148,651671433076911178170482335604643006804187616332068309555635201861,646734919404947560044017428056970955289239408735167569965589374790,318456628403429186679345969131121832931745294086810728736642177481945360901960,28383000809649264525760357229461876272993441997012917819462966769855407945,28383000809649264525760357229461854491597915442486421530492825427524069195,2934918790482452757756146017393143003619103313965795342530339880152039236985333580,232513542632646774995028846423751511995170785971547151872469379091030824232783,3464721778521638736054731107112039460980900070521111846392140346304336,12549970983939305716022134113685300165477039452944821795794404907339167058207255228738674467579730,2816296123794162519476241384257719152160582587471497169924279270190728015559927636,297424236713100378507421526,3109777922941762106782305396567,79549735483021384054013956982988648295153586093092184836712281,75109576449606548619027552336482543454,1399382006606136318199292309880445513148261,232513542632646774995028846423751511995176769931605520244801835112316283266918,2786653348949409573447807212095495047571755853997257917477293796153591949980477291,51628377713585477114539313929537587349319023467078003344189307,301057655846588688633407357,109621231840365317970403822337229443215505109428094,232516856212362532744424786183632901399497578699642517910677276940760725759979,232516856279762399412791805196561211829305260003607314327307332297126665693183]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2754123378885465682245687964409075430964824708345084669524970433945654041187695902810928080336037355176261265356968358960674510803144475412868700555288011246623717292261160025474775604692734670005746994391750207110786630113165446969423453276222534217702153378102192016249044934126706209462477946188841233531776101219134595137788798976567108632564408657682082213611536499810813988773566835872476810786874943057142488035811235070279686979748711767418122772095021841119231886626993803276273096917209567843672854568888215640596305565952951374976973769861502591237650668211876030221853663304170460916820372015134844597845270895673882295401630748752529709637761509946877717748759057566758022331517933973685908345988544483771133525651017233959282841785874668306756854556421383217779502855354816236276069514675717828435301793417883834473965844833288331797250743728811879966255057282784268752536551939300301220866167829479889859396007790422861177344512993651326528381264075078941522377527185706561468450332536136484794298629372326151465177501199036266811636618564510219350251595886118026233771498047171806301148536427122216482853281735844742249341020622627000314086775213554698224138540033156640084504542575758056680306208707789812193767769235597597730362871391492146530715506434206471959360559959281552343621810099906917275433658229656179072555593897473516444264657683822613163051175076245755556298340510423568444218984869921063560464167018444734325132057527123109634831721128238020040559282975019144733262767264123315041315499305592815031674343493703675409628503456689779990816860938100255113328138413419263383330606693734026585636949134146177340839860280071562424111020035294455940435640778993881934582206490410013334871199624594523078932026373161597674924885410725503117601698331686351020817254934541413875885506404705101507991312417630936239418989627846938892652597406282915629706067012978844963719100101708958378125862628379479950650724674696411324747076272980027657670083536533406256287543743523702907400214433769371562662289871942539791051028311734076755939767609495715678923642173365488423604518826611999619400293101455569213427626666280584772688557892588475620426019589192741760098951303022652108070084516747970289613678171041877763188171125941645432052770825632009460605617028942890443285350635844436284152837532802516691663194287903553511617910900060330861123341088768282992508790127558536134129470296124987293130720071319458324299890779051407956934920592110580202243908218334414376888290216194760286734481954204405447342692994843183483011759859493408698172720977207348696001662718570307080631045994806012483929432564740207904274438943973943641266792814784189531999540145103450765910819119590854738444865856102511697864655957466378700737125445604802350403118632647583914145511795664476879730847128933652079538437607607335456202374914877384582893045471376109974555986460985614243542739859503362771575369860605798359826851375644435221113830024994297086062204662649404194635105899940968087421053)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [22828642209828905192794641831461684838320874683743371764901480536357284388408361134380,422945697718682639628789521648832049745235700727669589447349283230,422945697007496941189588290993387713539193485016066507177664620960,4576211408288328098,3783299521305050683868794792355,24339961177118580614623372737948068,422940876193427025596881836161217279239540019849743247405005318565,422940876193427025596881836161217279239523094888268642596559432102,422940876193427025596881836161217279308875542382101074461928630695,36749391376205698673064,3464762924773967288592890075602654068886905676065156369892466192984489,301058836402119036642306474,379611415068972046080715179,2971192714266678324347779590572,10385792173607021534202577307347373,10385851606819492837555239128574382,343786147924092104428252122101772223571661326204375680656312917001907386591664,1434214584138876142055733960049559744790969125987011300997973442448694288169879883359336573361,156867727846904408840717657774124083635,9168609846400750492813478274312631,39881383658228796870613430416479365560,153552027870888401300793785,422939670229692228522306043358609111340338860844372073771136756182,422939670229692228522306076046321885030746892910288974878585825780,3464721778521638736054731374955128681283830130163184247780114553022967,422945496140241408815803848252116288988275773983115569181914212860,2456276161389500435097548663294,7870416797987819178001300456385023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 618444263037859084380687279827789814397347681814006756690386685640575234221748966494665585835593804262960124534943548975047945537249194502416525703166804044772601017013264720594820228525980852642681155394292191317132866057907300157357295223870612418278160099075958931710847426768050773316114231566938042930748378789148165548557144653630931398868875226421830219473151115232014976347482649355791065061603337714878352156708875928954125323689364332156405680456301868955431183387667044280218924678730590112698815780394504460334849646649481808864483225207252509409855774974957169179484751493134130296335269168067259922437468220056063606183079237620338069241354014521614746274636592501867612459892146847464555039402630794367365677636617302527360408196527229301833567280760328757038504379469854460589198211375420556592108417216051449326973392886462350939086959829709233444732673548737614338295035914506392875714994613009214032009800221230115881953182441511150741111931905995218466874837373539846749514972848071129851169586874692249637924634657244396092790731430030748885514493588659403615028763329301828153540557866889574739813456181653463806682169006054002060002213180140980408120913439932136092883808302403267647523346254853247047190196911278001833372787983555425783934866321857194614482322941654251818824926519106451463114945394939346841293000719500119121131897367947549732383742732107664163700926433809796935193305158080410455492395850452486074024321468896941907082948832453386762265082754215385645332871129910783415963483865897143244534717388540968448342228311428115423214979761704428454045169049625343593198664603416212923662100741212233465204219635642907178822464191486544697628493913992607668491101355193459432987409828177476181992265958276875616577795590583809181293697164782102790546236948436556224029145648065322519499588332361770310025731589613243719220417534299319106469760212344086260594142828607679908049429387982987150662994012841201048061332403800929542456035208570099763682495030371212794595536416454153513353111271120212343814635204770964313656844777618015921089068939400487963327254513644550978464369935555421804757928020060225584258263281500818875770880556723951012660509197554036762722061223770069010999236898997403570032771725214959986921461151498616218195068968082573059198573125264304308568630034798460518451484926387300102712303092178191563981218915116828017158867981290467485640569207363393760924673747212881004132034380993429899954495903675098083311448034054086248425550216829218631306613647598644704870752785298865600360402237139942809863428863827848224311205054340852081327951586054599807135135046212488611701594738590004243921382725642485796250671755922800038255573164213939636420153799696650764085344228855574458758650149269945341452330251684039322770375172116864759363340855804662262745789769421160555409209764858464226553333387005993763577555196939844384509631794474131474112204411150254)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51628377713585477114539315923379789013917616782435697739344411,28383000809649264525760357229461870825151608539463623179538453975317752349,3783299521305122719464814520863,422939670229692228522306076046321885080264494481704185874550794791,3050435381382128947448821459498,769311450734115503161310874962464268161165871075306057,2971186667128732985179490134606,9817805417297810922429209673673297,3109815400085126236027799710297,422944692818431650387718142193251497066061313871913976600473283163,28383000809649264525760357229461876269669803961399797098670078099636857436,51628377713585477114539313929537607161195355311620918429002371,422944692892006404683719542659811728204694698113775312335420172942,51628377713585477114539313929537617064715669594663117621996175,109621231840365317970403822326013606639308101692051,26566338247969645963931,35273525723131891067549,28383162633512583462580806353979896911060832073617158200968302343746923168,664302963572076130396118206646036343171745,6302292201365414686840723829057827498288383425499798874787,3050424501049644292008307174053,422945697007496941189588290993387713430245089708989707844466780930,85080734083962072817891212690069269251,5621571819771138089416594951686951604564684950960553788444665883568922,310731423892980920827292444,3464771149885414942225107279817833478703446948956510145494636366342946,1383011229173937655855901420214105060191015,1682523518415794173261878370720095190788906,11463633935661601527721851155650275512750451499,3464767863898741826863821329913378831086043541337931971852279567788903,28383270468361733860724302711232667976346848654433898602324287720755997545,3464721778521638736054731196549153134603168605832884808446652762237845,232516635100351708358609334202785876284146229860391407876612171168252020337663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 569322565249188644732903369603787237588539074141421118871145412035743491749052521027864040596925238409034612070727665497236731147072441492742606185246162992058620275864967926132513080797500256511037837927579070075401507440201760351324425782098177512733998486201047712590406324398213727961518417606558671463284563607337093298743729842766927935821018701033255434945935170761043282973514123183661214287917520916079943203697634756618544596955389465375909879646455019764065631230416384349889840897949657915714385967340544941839739819897794477836900635828801473865631883001212746987210769425911972724227764499641272256100689192983405294467482176123958988089092321788283868306251607840487020167631809327591337141892841205084233605749082523944955423218182857854324228720657638586846451023736221947887984553089133430819372204336365101973985886913663866326696623519069963985473967344272123281776529121326371518036282045994058228675391217738105768874479453125696796728118855371527596923310065816513630673934462058736506263960690706713762307606150046359221642463773716859758413397934050858902587912306071320588762342096080401617787001417980216592919021887974743116559135984950133524787611652369150753026956018181242846180773992898062185763406247331361392020288670705796193656668517574701266998255927893142448450418993238229598605737671816181996395772807048562184750084634163819303890565502817291709772805175001294763010143727599290462253189083171425600390568043307413075424841331016633383241414250507883925640752183630771762885795751790525691230284137617945578688855984552094734461734132302708651338443537209635492440815849172411439336681722536036029495253091587921841443836108206454777317553780700094603372458985381960927794015872397523267272296449677529846005165110923655580871464883290123062023560740068924239199335056302893511071562958708247990693186221709261352759460814784035050901747400176198026785909823438233215408291588229035378198288216381420256687934902974655391000680623320604158785948500358816711074081877719983059598202673942930899375568795541148564811952306837396080867385633192387323007735371018583149468139907131895602549560385605449302355870366936326831798879902212884257407576047494317196480027291499677542148035015386785686713176170962100887638869683708269408819243065437194458658913007420909439710755686668062608960962912019245366640210692311267193500703430881695848523528723851947687211663623789795256717340703003151631639867971986305643989871950126587015129890225600124926929603070803342176684489724439418652170767891806155841839332993471610729774226689915415175594747752313579097309350442512716822449988053021995714713828335398203226645095853775716578681038255816424316325272909156604381525972958610202780818992890456241159362800347613413012214736099357456647455228694916540550138688721102050826149912851591414270448214424028498395981529130259645727661554838196345078749973901809443664001654674211678902406889919354019430367428446326667521444727851672912658879509754)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302382007352962213599507376453097364756992648460186856549,46493628113759759310896570219405237170892314100919138997202962749294816358,287144239879220356423263423633149570156,12549970983939305716022134113685300165477039452942262473056105855983552057606975312737058540530805,3464721778521638736054731107177389628031859333168919701103641696840830,23041411575373391781799358620020219,51628966284663543328476762026589107761285770678976925852970492,6302292201365414686833412101099455791819588706447022566909,6302376021042255706221154414160006840464221345806749216254,6302367041576195945153624970720394631621348579757205171711]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2709152836204710902919984225694621505041003495777643511032268456295526976108307417806862153824922618661396070782414322526957083576206604632235499608308232333341838511079433096599956311644557215586741573087697011521889398680616076724069266925310235163236155667550622830024423100767425340275553207067470473023077451643962754045898913905778766749145167086618920860624767017299089385331598466970812457271677811872019902786474552952762053925955814150655020894752425917979261465467612100999904267533706196038337937876868137513919026751381315246676849180046525481473462095043713112789855202742613261998620568707581366035866675949447480626512456441912794035951914844263432355973246014306816959049350719423284612504892265177467109555614426146277801201243272081275768062716168100789446265933836547729926834763730754512301302137538464147254893785196927525360501135200988814810061460859537342666791483926648455572426250939091125707973777928003668259419944936480429056381145141592085245614150333360814490785246580564820510128160933934331403496878163358329269388065742337733900353152638119346059272724499977280748025748402407526164585305849943335031710716504114560221915498340323326545155049449558278582121179531155345019880479489675166892309543371555027147695140744644843988872418241267015766284659945502412165477606861756421490311093815031634012695258287659536048074155765773944695844749376544583770446552284989765467004611429636245370148411016532026103714707176756999941962928730678981522490167677656886385548955407218664212635951288673093856671126849401260469095888005397953718580993825512272781577378895848743022980640288945475590141332793101228081176174114352850750136304990758959116881216115917615023799840952385294946822155492577638974382320709895123601575267163603975264643009733532291143432105751103319848276757545828059653593203477314080540749355086779436512981124154907712904061171868172890707376641676220645805700274637772213993431633888535507530981484393545338366969132214115945021582111375576680036444352776642431182649633418058171331763180246823622776194014688854506347468094851240763055788709104738611733009707970482574660876955366597842133840444033066077851427056593995736112445607280972988011032706064056657822415850615738427778988781093350866236538572584130149483923035291379953422761558631176993626781507930128648945450307152030217521263924983516693362434674719567583366580355066874712178124481967910261825603542176817333963471456266855005707211936129813139648004333464127920892756488073114827978843315910438318128193827630267131455717952394073260905620557662971639318419708210016667683684596484513128284026364110504774932924012130774601812129722627209360959288109736655967889331885408409096753214788944101336097957145002410582790812801417004887039739362082592094323807746404936314164912606500264594204471571994941091629682198128094738377952122781739690055037586663105118940)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93911471983275036317607940749815937754803727675110]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 231 s15 11776 (Replay.Compact.unpack 231 11776 80152929366459276557094430660589264252868791763399999309642254079049336767555009088751541017406599306936292872509798015005898091967973108235026711688575552722911771616809942372620555403148241012402755780199016343467165587482431714568423805344859249286719723752531803528859565488943726703515503368970444020510075831817487090651306684079543501771593614826246553412267820719190794535500060674388544813744113873252905439370508694925223312491923636487314171806264335901768312531071877044086139330598129578956566390352531060921315611442516691689876807230555468137956347660733808231871704103957733956327638205485557599719505764157490314979284246360154756688668334278682296274477009822957728191580200758136816529462045832818031401785844205170288844020288643049376091709385802417093647216977337445138744585520704087491855055480979927683462523398662742666579649560882849471974306396663863464473049853250677995871092019381477037647301738478042841113577082078848482397398721411928106677630006794877624237041955212907879497035450807373727203745975908869349684791914097385520776586961617926773044522076331561654368998661379524630568219097068670689231677407701833660632735901862842454545973455213822511998741238688607609273274332004840336168063255694444477552837050158954554908469001209035379362446689189673204427177878500652134341655862265112758711557185142132989952080540636885013622617966157674486)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526957153335994299328077318714571648466978592562618061291520 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12006
  rw [show get s16 12006 = 231584178501592337526957153335994299328077318714571648466978592562618061291520 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have bit11 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337526957153335994299328077318714571648466978592562618061291520 : Nat).testBit i → i=45 ∨ i=53 ∨ i=59 ∨ i=97 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526957153335994299328077318714571648466978592562618061291520 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526957153335994299328077318714571648466978592562618061291520 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526957153335994299328077318714571648466978592562618061291520 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=97 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
