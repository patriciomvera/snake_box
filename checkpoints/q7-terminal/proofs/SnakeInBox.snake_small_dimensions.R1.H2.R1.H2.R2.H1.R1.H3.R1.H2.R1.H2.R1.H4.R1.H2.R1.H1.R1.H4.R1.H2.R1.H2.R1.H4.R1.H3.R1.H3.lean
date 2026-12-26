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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217707533))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 97317584773257)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 46731190542357))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 117108257235091) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019))))) (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 1253401) (leaf 48932092846103))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307817394327)) (.fork (leaf 119307280507017) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 1269787))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))) (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763)))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 120407194820755)) (.fork (leaf 18143888236565) (leaf 15944730714125))) (.fork (.fork (leaf 51131384569883) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))) (.fork (.fork (leaf 52228882915343) (leaf 52228882882575)) (.fork (leaf 52231030431767) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 8265006124671624773784) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417767637123)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))) (.fork (.fork (leaf 55528357404707) (leaf 29140078370853)) (.fork (leaf 29140078338053) (leaf 55528894341157))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905424130211) (leaf 125905424130181)) (.fork (leaf 1368103) (leaf 56628540203047))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005338427555))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 1384489) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 128104447402149)) (.fork (leaf 97318121824393) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 128104984289445)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 8633913991695816810634))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131685) (leaf 24741897609229)))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 59926672416805) (leaf 59926403915789))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 131404458762415) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 26941189365777))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 62125695688721) (leaf 35737416605737)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 97318390276241) (leaf 8855301943827497320592))))) (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945163427)))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 1499191))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 101717107875993) (leaf 136901614297257))))) (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 136901614182553)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 1548349)))) (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244527))))) (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 9371810785588751483038)) (.fork (leaf 35738222010417) (leaf 35738222010401))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70922862567481) (leaf 35738221944865)) (.fork (leaf 70922862567473) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 55531042086981)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807)))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 74)) (.fork (leaf 202) (leaf 7181295691))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 63227757764691))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555816989)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556701))))) (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053766869)) (.fork (leaf 139103053717709) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658223678075989245982)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690018385) (leaf 53332690018337))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555735073) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 1859683))) (.fork (.fork (leaf 63229100073059) (leaf 63229100089443)) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 69826572574827)))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110621361574202983892762670)) (.fork (leaf 132507192058031) (leaf 131407411994799))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (leaf 62129856946225)))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129856716849) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363505)) (.fork (leaf 141303419347121) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315699))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))) (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 66528440295513))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))) (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 69827377979507) (leaf 68727732068459))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224653533) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304359002353) (leaf 141304358969585))) (.fork (.fork (leaf 141304224751857) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))) (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3227913) (leaf 3326217))))) (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3162383)) (.fork (leaf 3211535) (leaf 3244303))) (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3277077) (leaf 3211543)))) (.fork (.fork (.fork (leaf 3277079) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3375389) (leaf 3391773))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3227943)))) (.fork (.fork (.fork (leaf 3309863) (leaf 3424553)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3408175))))) (.fork (.fork (.fork (.fork (leaf 3522863) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3359031) (leaf 3359035)))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3342661)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3457357)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3424599) (leaf 3359067)))) (.fork (.fork (.fork (leaf 3539291) (leaf 3178845)) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3211625) (leaf 3342697)) (.fork (leaf 3457387) (leaf 3211631)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3252619))))) (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279))))) (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879)))) (.fork (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10604339230) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695755) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15301640203) (leaf 15301959780))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336)))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 105562780467216) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 139647641436176))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 95667712540696) (leaf 105563317338136))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 86871887822876))) (.fork (.fork (leaf 95667980976156) (leaf 105563585773596)) (.fork (leaf 10469629980) (leaf 13892812828))))) (.fork (.fork (.fork (.fork (leaf 116558702215196) (leaf 125354795368476)) (.fork (leaf 136349911810076) (leaf 139648446742556))) (.fork (.fork (leaf 95668115193886) (leaf 105563719991326)) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 125356003328046)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (.fork (leaf 125357211287616) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15301640271) (leaf 15302516836))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 136353669906516)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 6 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 51 1 (by decide)),(m.bitC 51 5 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 31 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,39464439815,43759407112,39464570889,43759538186,28589718409228,46182978195469,81367350284302,151736094461967,81369497767952,327691245096977,362875617185810,433244361363475,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,59379802542107,85771840229404,94567933251613,376077273894942,376077810765855,393671070552096,499224186818593,19596021794,23354118179,27649085476,62015180838,62015639591,62013018152,178140481753130,195732667797547,230917039886380,160547220000813,195734815412270,230919187501103,230921334984752,230917037920305,477242008440882,442056560644148,477242006474806,28725186615,398961164933269543421546553,55572860986,58794086459,63089053756,55033827389,63089119294,63089512511,63086891072,34536232497912903700546,178141555494979,169343313154116,239718501879877,204529832726598,486039175204935,521223547293768,21745864778,25503961164,29798928462,21206896720,56109797458,59867893844,64162861142,55570829400,32174977212080062009433,477245766996058,490440443531355,543217001664604,477245765029981,490439904563294,208932176760927,204533591281760,208931637792865,490441517404258,244119770468451,244119231500388,512434434576485,525629111111782,543221297156199,525628574109800,543222907768937,525628572143722,239722258862187,244120305373292,525630184984685,521231599505518,31947657327,33021399152,31410196593,31409672306,31408623731,33021464692,31947067509,31946543222,31945494647,33020809336,33020285049,33019236474,26577834107,26576785532,22281818237,66311590014,67385331839,65774129280,65773604993,65772556418,67385397379,66311000196,66310475909,66309427334,67384742023,67383169160,60941766793,60940718218,56645750923,302267762492004626020765836,274910391472269,266113223659662,266113222611087,274909317206160,274909316681873,274909315633298,257312834621587,257308539654292,556419732115605,547622564827286,547622564302999,556418657849496,556418657325209,538822176313498,279308438048923,266113761120412,266113760596125,279307900653726,279307900129439,261711418069152,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220758712488,543216463745193,279309511921834,274910928015531,274910926442668,279308974526637,279308974002350,279308972953775,270508584964272,270504289996977,560818852565170,556420268658867,556420268134580,560818315169973,560818314645686,379611858025047785011482808,25962752060549764298613802255945914,25962752060549764190503218990452924,3723878398533908715133967536318,295012731564574974149791936,25962752021863400147132925538177217,25962752021863252519119547878772930,164844231180928110042057451347925373130,3367337155829698736959615799499,1851340786573205404646491160354512563736780,311907879299243541086212302,23909610725211147210959,2416152785,4026765523,6174249172,10469216469,36780085463,38390698201,40538181851,44833149149,3490025695,4026896609,7248122083,11543089381,38390829287,41612054761,45907022059,120960507810028,129756600832237,116561923903726,116561923379439,129756063437040,129756062912753,402469311058162,402469310533875,391704363136410020340699380,391706724319651455163306229,391706724463766643239162102,31289353326164871090423,33650536567599693697272,394124871286943072905269497,33945864629959086248186,191337842970875,472847183614204,481643276636413,468448598135038,481642737668351,235322603573504,235323140444417,508035851194626,516831944216835,503637265715460,508035312226565,25962752079892577304348280902127879,25962752060549764262585005237047561,25962752079897299832976133247766795,101210296589,110874169614,86178107663,3179177518985515584926566912272,379619974628471217820340498,19797899952565706490440786109403413,111947714838,86177911064,111947911449,102821105946,110876397851,295012141304800008190693660,114094936349,29856974723800339790458176694391070,25070326037989090763931326180462881,25475964284228668315065503156441380,461828554846805744978694438,473913975381508598435877159,2476177510334555939557612818728,494455678061052546466844970,24339961177120204072243441976840493,23041778044314926414897535674814767,22068380863841420033864592079065392,295012731600610359648588082,2139382855178826834701491671347,113021456692,82956423477,116241895734,116243075387,301056917940763964056211773,24989077512599129068293972283920702,2416744296976998214624686018880,3793203039553154290014651683137,85080409585215455019622469322819801415,5709682305685905030576451060872606052309700936,2416735832577565334771339530569,291385511383846930658562379,36750364204313750999373,295010370147117758516138319,278084965896596592349352273,20203726420095426365493659035701589,3060342529211794655077981491542,85080896343200216257398988732896514394,113023684956,102284235101,110874038622,2436495720376259463441191375199,297423793991242605182685536,28042366043830084112738,229723062631056051436032355,102284431718,696981374102783336584288512231770890441064,15416443854579744614076152982016361,2466273990020326953745671557482,110337495403,696979375635865440794415236090395668844909,478750269027835068952154478,484784271504135513069195632,102285480306,3819501137640591732,301050571450086497807700342,2525627403204806843238224007544,113022505337,3783299521305122794240196153722,308303240906006947791933822,470287788290532664729211264,105505984897,8600633083084023788327799076557187,3644777174263631533926868586884,470277161668759962972721541,67797605706495997883648211980384342409,301058836672367999631790474,301055294375075096216506765,84567036303,664302963572076130396118206641637491347857,1881890119114936044387171766674,3119763660248158960297195803027,27009186215327559356820,105505788309,3723877189608053071708579172759,111948763544,301056475002715806500065690,2198841456864400492345567285659,3050424501049752422387882791324,111950074269,3793203041324257920268678074783,102284038560,25475964356764217491936660864536994,193449531919818659144962467,295012731672674566863458724,101211345317,3179184781248341435960600039847,46773449806549502104435078530350984275945695023530,2515715418195150098764623778221,696982703330274003277621201394617241899440,297430878405763610013012401,3050428136091370625695795515826,3169281252668854067275066937779,2436495720376259463441191571892,2466273982050450724810612576693,308303240906033336071000502,696981374102783336584288512231770889916856,26043228021892487421968038046601663,2495908377567178661045159596481,3763492480381408740881655828930,37487513221969311994307,3050406367162458202950262493637,37193103907128847929799,3525793483219698919142050632136,25962752060549764298607202233389514,25475914766626949163754738743677388,30830530399284500837764638853992910,28558900509164714133691707377095119,5397395638355251557166957296275062692178432464,3179170265135377921183987667409,16877015031739133515244394089550290,1742383307444945351012292010467320556065243,26043812399715369225589548931256800,2050233036544253600620505764323,301058836456188620449812965,14273604063897564252413420498237526976251990510,250274653576205597506572785,24989077542822864908519858592584178,3773395991840173693417729036787,70456386216624323759461067773664432631,23041728506159402222755218484400632,111946928633,86177124858,372358007887384040822149628,43204940494870398008804077117526118910,2198811232685478125122112393727]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2720819271917492191872143270333777344334147483068359226793656856993852978977590680580994923215446797899705536410589959668780707998379762014184052838297351404395281653526182342566334976128375126703324414857545425100296711461624051406166545245694817068196005448344328798881420087865602702216416067048545251509043052194288861262699496385747861490772193197527316845090273088725313138599108275423584663459803161501876995379131903056208051928308465876380316724630277655066428110128049495942937130932627794639226666351361846919518856311338870056234848441804489964616231097435043223112325002870663838105329770179706956547775617930509455108332931168297239335241223879696707159754654270583899134512448420855145187053917611770279490625308661168634066218847854780277557741264578883368568602566073891447437554930428086959424256100644706414371073231224022808513561112635472243636235557836883956738453323646995633972491731069323696378131900151178914399787792063275353164115300853184377537003779993664948614357268184147982824440486267239424075842380433289125303784301089949232714341534952447542057924524816700722695032661308102125256451113183898678072934468465983335616738807097202964652185741977244651072365670955770399724261573032132164944797388566349906799808910087699238342634632802115322334026350090988939428975119577396402378152444167997408050016221019454458226570050871729615555284480442726510528168796591553821447238890034267330501710049756018767188558995203594229219133188921970307730316364093221135511120499571793163625700390061067365051079957625729540589678923261575376305562779379625601413950606459136688978063907581474455194727351409595927126165843905001934704289287051772331333873449993909474384699388855222352037227718264085882273880972825166267696350001148126239085922123860523342502387361582565971921174535484435300021740140825725466986617827101516446228230965966381797740110285376659044773296659754857636027513958577462339781643155660418822802639065940654087685174345539082728543596123931486882052395905012878184549457064918690988984274389027928984754629266426030947960156171345608602453566264861744627547658557865756075249188062186704749970484327242202535750105889703356516953752547950184414324763262612441646119150674675091565523660758341431603592665689762991931708996438205054265500518786270071989104775046631725849276635486965059816570078215873047314955161105068638572273529165407767152462935834054397362237715156554680617060274951423463074510500729144295029463968881286338990073254424144291209488204093266556070268471794162591501015477860437092982759066991868441544231688486613643954167672898021225866958866162374816477853341507771583609572813592035415543967658784393163445298956569240575991632162876205433805754653435640023996409882251417703851595441737521598047445748238641368470180367164766098338872526461133085372132757185975851728371665177344776027270761108298354740214437794175656071275941463177895239566163753181766979618017305952740210282251040172330908267930293058187332960526787338078011136838382663574423655969717450528358834172374451052375017690339684075640617209551207784158427912420288684683158530688801520336616356750212273879108031469919387336511094742920818057876195515440625898191557990506618129048696850854017790483054283679174444898158760001526129675964284831688836270102587793748605221870210797045398702491333276098051073273693972812384917589280518535501633949030629889886222096327246429788702607798794125398822391688648220207547913829016504177546268837765114670272201878311372969130205405598113370788991007971220753780352040391707624493669294970721381200040871719190284087936287776970874951906922125761775073565490598252827505181434405783673402821632883270580454869791362041084982176523225734448172967866234551618321104092861419752507967912900496281714346810441714466120841409392779384825228300574593345356479099069804446647818560995922517906217693528885217931219351348528399070156603408698383048118412949475505185891223146170939374739615467265343521426577193137409549733693364837936393987492793599664525914464343229217199425966800174700905303718653365738300986409188115718604174990058633787411799233945695144292479001556914448661764118284270474263029652516001063698243256322)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115170382342,94768239111,2436495720376259463445487063560,461828554846790351815905802,3367340786149004507199608328715,3050356800613450082208637424141,59818018515166774244110451217749119505,37635916008439206875669,30992789678531565930422283925426710,30830530399284500837729454481379863,30830520495764186554687255288386072,1938453072505124126963317885601132298506778,30506011840789780536677421177147932,479948568225676996370371102,301058541254246842370396705,297423793991242607867564583,101210690088,696982703249649478249851455884525466817066,24989077512599129068293976579412523,479958604479581744309408301,70457359891139638563532955323616924208,250275687007998150288773681,110873776690,86177714739,696975387951878086046353748768250269405748,3060266366442401038075685769781,631607277945756658586032111525664624611894,16795033614405725789922482620338746,115168023099,3733781910583005487027845075516,696982703006230821012279327862065770959422,3773381483992360453135567295039,25475914766627096899847914417197632,1938453072505124126963317885607733932200514,696982703574227489305465605738508566008387,30830530399284500837764636974944837,28558900509164714169720504127623750,308312981777792938081489479,461828407164757958756635214,1257893376615039338133994246739,301058836672297609680687700,24502240263406274219370601326875221,3783299521304960605267365433943,305895130246575282252059225,114097164890,115168154203,4129879201086446822857483096669,3723877189608053071699988222559,27585315141253940271372237661835873,101209379426,116242879077,25475914766626949163759140548285030,30830530399284500837764638585557607,3109858930269051490465220039274,459410555597551108461859436,3763492480676610742045980365421,84566512239,28558900509164714133691705498047089,102283252338,3773352469772257303686535320179,3773352469772257303688145932916,2436495720376259463445486867061,115169989238,379621450313938518376616568,28558900509164714133691707108659833,23041728506161468258095874416710266,30506011840789780536692826153063035,2842457828299892150154004599421,85080734083956028483959120700346536575,77103986340849304360926141043612717698,3367345621852282965716307153539,124241644672736649911964044204494490398138194072196,619653317740454399350414188670753913936295934185935511,301050571432061101766021807,25962752060549764298616000473764552,64282597970344023908634002757009452514980654630374208683283163,1742383309311333130874239615381561818223339,102821303060,696982703330828645146361929322973008728856,696979375635865440794415236090395400508186,2050260844347294318453101957921,11463955188138841785496983501903808759804105507,2416739461273719756106645017380,3783299521305122770042350048037,2080014525801965732134944946546010033034022,3763492480381408725488492253991,2466271570988042082564615312168,31289353326164871648041,3169340499331282296842927215402,3109780340941191465814249509675,25962752021863695313034906650448684,3763492480381300654490599133997,25962752096817538850997489246409519,111947453232,3179160593728676871368181158706,162184964378319173067663356096038966067,86177518389,3763492480381408776077034001206,3109852885197285618142229107511,3050424501787622185336264856376,11463710174864718435973047932525466877852816190,3729382960772813634,114094019395,113020539716,110873252677,10304662483201962970547870919430983,253900692985116129179112265,93912854705704583090589626885999101724687640990539,571742174032912832430850755511723606807372,250274653864471162325865295,28558900526089675536221329599468368,6302331117500530324397902371549838869334555949298068394868,241814238730091270764696437,28382771648456486242832563161517192229660465385651863354748380473761239974,2080014525801965717620751525415156205392808,2268127411667032521142139196342,461828554846790343225611197,3464693804743223418309406391504366529165449048959442632601474501514191,6302241317359212370746935562416454047702492627659423912932,1904777176937932284898542434399344408821280100623665912788142418075859042983908351]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 845559753419756921866481161360963889848236182116796269659535632350745427768307719740045155782596166949514790398048644418408784006307102377446892807952781186638887270114856716728379319518619669520862243202608611799351976053727191010996215102064208206961505298083048474509011875712797547258325606959114847308272783669939017174338973303188621626651255330684226886988853915575998247279494875445962689915566273261446860068035609549833293939683467289111721264216470035262711656587717851916069256889863567026240042814558659299200312558720958054389641114038806022703221965963291280913712677532139067321238058388135524490825387710327906737926726519925905599273708648996461578938658179628754101895711530518017056254299072756608806355833160249891121821682216332584585735965319489197368793580181369083264769996303464753682122710937509799724752709928100338108413983337726641395939460191103210028485018453634918457950392955765266941017753590872724842600525066902320225378385882357337523038758542300611914226326268842708568183908158416887250461573277391616200048728658519723413151777817249269889226868968299666753602179958741002017648536528913072627107947863298739317588182930117366516456226632616988209101441097117731264956496620401224140405579798636029452261107547852375157196147688125820696732512059690156294546814313648385876714204375198936582446967907335743456659915392478646100094074426302635476301888232778881275410230311517123474120417266464118203807973997369705746314515065507774528027817588122867059866347444658525048281152620628362447500314054119134282198868265294098610716264519888458868720171479510607243253263078334314246691879125881846487738277246594086424285562461762497946073642351350712291089576746559183803636838984075904476875857413372762720091048565631476404400224795618966927813968978312088880140430335777126021732829293717528076659005982790200510397039353874373197059242568090797250904052011871749531940197449262299365497389034287750822849235224258531454674499681611923352501882502603663618165014506716882583330351332047174758243834010308031289068837942966940608316301045963030342447838827717443118287718718486376315917423835114668143277571170652281991753677991670870336999531895038634903106963824580026855938621141683198616186459464890728201109352908496386936364085651455025062097481289011959424331497385956138148328240587418704746944390499128454546996341632509839338614386334921966350903322364124766464204248393722803743591870568678911093495312018413269779669686878691569600036398155497584618980264963178632326934712321309997936384656788471770906843410168791453542549760258078713274299412906616196460214407784129866490559835041792742598550102155621039126344130105869736094594195129883937127438057880251362624840577346081871132397521995854886912438229801165956568479047008006315254723011055187331599865635842806790185674757998518638201804109910120990281334231328054618892793655096159128743676462745656272831375207003354320136127936019074505660290868249583151761899828324402370372397961348624909581647391645408871775949043800278703014049182221048611785288517287091801775593813067734871016516176582900097706130489436684426041853430406625510981503310641100631345218637541450568059346390241872095899728466781977720821386640572942909)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [249922448552422044946299815446302037025,29856974723799011120428926998320250,24583548243775866126092999677252758,2436488466673677744486849549519,372366714822651027402134795,24340010715273661904777133165548841,2466199027616526871086307972399,5397335743342004957008384139956039195459458361,23041728506159402222755220095014292,85080896313544063617944993504364598678,93910713752493768405696016640294957033803425945026,28383297448057268208642851083706189918989147718941384139839761185129272773,34831632655246777521607,25475944477188039748974511996179912,3050424501049698372594478257610,696981373615926283982748220930853237167564,111949288909,2416744296976998214634350712270,3733767407458171298338078070223,189424401348636873194902144500269454805,680645824944624516937202231289189549872606,301057360662648111433389535,2436545287220325404174139561440,696973397761173752458366480077895551161827,454574999821002989960435173,29856974723800339718409370964760038,379620269776376397172643303,1747775316915505365225059051482657567086062,37192743583977506772466,275656339557155325174388211,3783299521304906568672933287412,85080896283817780883480220993607144949,116241962486,2436495720376259463439580763639,23909826915584906827257,28337117550869238257147,302267467254038449236809213,33649779844097590302207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 186223305220984970512225262433450467642280776027954034890875538243141078715789071753438299986466692678359065555152191621973893011532479467503455775652007041029744987277771079861271041701480690657204809605236289047564048315315927948930924789932488601898320472185068530894597764216729493420545023139593707869509832822417467805110327640256256596402075439505651466222912844170612989459866317744979067366903843488769488299489630822639827958530460361816713639847209889414421306310686511669974511313528306620344005332141932715082157724237906174073504392161493099578702679138788628128593313187171885617475825727103018661969900796404621833110553780399548793372224678161005048270687479943886030668960264843118789108109423219890448676921526148315683444707149546064057063019985251274079908339401924358883150072464999338655122562719969323399496507546004217803576053747473129027257069313963440248427484108395867353691888289894377791335315447075033531118902743845624276422669061003287467395971526126490630093842801721364933373592305308393043002482773517766188142453693541683363070840209683580810566473144896616506686744579951812553796377656594877908887507546292778490183146627246660066689666832188267327880490033604566109498633398587906938976417915616253329653214289735252720521586271639249860054338982232396277475529142107188717203587717242931922021697429305961568087361068394811825140547727350411151417691330637235517535458266642299124116963169985576740075216919551753162223551800439663215595392584432866463580957285832441632378193562551103625936827086731984067116410330024721306083456079716278975339456089392426453063957273532807534010994366208795962126423333703248632150385246060816482489025808702906395733837762455682145617448210762579574012495407950294236159322577785623793674887522057334415140837937594707643611011592222519927730791051099379240016492521132103536746438066004801228364894788341462425149639227119309443391403545819953700003379089199582279695549814114128585878572886369031545460030712161493917715280361874685228040470922629936576417982835485499054135482433927792465173886640677640186226384297863039404618744579199338339079729993624396432298065678428053159284587649425317298703915274221269304047149581827822627697197488372316105862535083302875291394409920384742778929585798273442797712346586141765198053057813200393153791844478969660679240143972171940668771019987027645246308100768000798681071511623990002300815154793637886641398032275283031257150686820506622603300701383392329251719844082128082580688762759184300892690151086609770171079932757205765439902814310736623595920761157836270679843913367991402918918778755881485334799139511937989899920840445966965860588747400195037428908506909044233650858829857729884850505109217721343541585702016678417413055477957404518487304367980969175063897164615238625111423019572657209548677251921740886329717138813977014341091603921861975747872161871704112364063079792431031690836289655168330706640069844815761)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36601258895891119216129,23909718829193849738755,383168100815253521239532163320635263188547134939371013,288967363785980987213878791,32321614270791040505353,696981373615698460698393135481845781009931,3763492480381300700669818607116,696970071039894946381681397786508253992462,25962752079892577412450068075025935,2436488466673677744489534002704,37191554706249824998930,34240472037204135482900,102822352406,37486702611429177890328,470287197922664710911759898,459410703171527897864082972,1904778086312758943805829877180544393934823685882268665483438323616141301446514208,422944692818410689164655838353672900654483825452749814552461743649,422945697007586746081098874417845866662254391625412477854858778147,422945697007586747542600511748748784865939224341695497510791321124,422945697399953502335926667838921400732886949865734820147240539685,422942885233841153210822341894740927327555741618191577899668510246,51628990873437328203023961805559461958012670594723755379299879,51628524896018778315439278044185372529723578897604066579748392,422943085953962142038708636468106671042060596175793940269798692394,422944692892006401028984178430199012204663118378787723062633993771,28383337897849894568538642878068562454263998698325741841718643529608500780,422940876021784528941233528898461484159888913237444821605896590893,391706724409732243803739694,422944692818410696837807059626154851592078234014526426085661775408,3763492480381408751883483223602,36750039967126250624565,340930363327552033328272950,442485446296811935570007607,336094070185633119124133432,319167042423477278177629753,319167042423459685991585338,355439244482730615270086203,423142632894712303955416636,285340291935918021595534909,372364058473490014717515326,379621450313938522672109119,297422908529495076428682816,308303240906033340366493249,279289906697023172663088706,2971186666981249111185874327107,3723878398533908715125376587332,3763492480381408787059264886341,3763491271455481050856539723334,3723878398533908730530352502343,3109856503562975099229216085576,493256788495342665231177289,493257378863210619048629834,4278468278593876283036271449675,4090301392622498481251604567629,4209126711137056274081923864143,4209143638755366494641562392145,115168220754,113023030867,4169524719433412293938318612053,104430278230,475112864947218479671547480,475123491568991181428037210,106577565275,106578548316,484794307758040261008234078,489619974782594029768021600,109798790753,109798987362,51628622987707476646978300587237899999671872931939120926070372,51628622987707476646978300587237899982746911457334312480183909,51628622987707476646978300587237969335194405289766177849382502,51628622987707476646978300587237899994836169653480604227245671,51628622987707476646978300587237899958566033197239954514876008,422945697252771063189120729982041689744561456072427388241536521835,51628622987707476646978300587237899958566033287325143350548076,30255578934535570724462,34682797512225863112303,4863988760683452018,4863953572553266805,4863988756925355640,6302196417836348849979497353882898766428012377292590716539,6302196417836348849979497191504779693443252479324264502913,1198451700629332496592531134085,2505892906980683546669371758214,2505885652097600298778958632583,4169536812676645655879899420296,422933242305866709229830512488159051759148388286475059472606074509,291385954105665107338073743,422937259798105911383083142857852228669987457876318405618468034197,2476148492572930182314990343830,1904774467147267803964111801210322630022839815342137355257981581336414126945506970,2525695107773648276458404779675,34240472021809630516893,20447046011897116604632826269275807,308312981777792936201655968,3763492480381300689674971223713,210375525601278711494121122,249912064196397928856942538901195331237,167502525477800362327216208234809530024,279812878904908069674180437794372589234,85080896313483610685307660605618067124,2416739461273719753907621893815,5709671412662073875523515135925491547635226296,20284846164660682419062520606201529,2436525944407211570107343935162,2416739461273719729718365951675,17039478995369703277653095779545717292116383421,2436488466673677744489534297790,34978377824552296486591,85080896313483610685307660605617280706,411048357058066173695497924,166173297343346817027320409715485775557,1904752752817212220786286578979746321045099693202219498527124613058651494263723719,10385831803403871311258012858881751,373576969906822835255121624,3060342538067312729345789695705,77103986340849304360926145442464536282,279811905220486822755186768686405523164,3723878398533656513547049146077,277153449228916991009379161167478527711,460619480228118677377423073,3763492480381300674281539540708,29856974723800044570495395517994725,24989077562165678022353925388539622,10385831797359241744817104956593896,36601637270827585771242,5174273840196140618334971227265175119138002667,82955900652,3060299007143878265346250643181,82955769584,3109852882245806566348700849905,3109858921414632362678089488114,26043881727984345999176293940336376,19148892559436573398894741836928761,3050424501049698372588841572091,22717170333585195676965467746670332,2832520458062155433599218325246,26043881727981984815934859117729540,1125473186273193690495435806302118689965776031868655371,117291216067217618419757989511375169434893341103903,51628598500707185432640475052273586702523113951480974876776226,2436553755900015493231129433891,422939670965385872398418471275176110916061659845865683861695272740,3464744815384672066106510447764546273111853793085091310249262101993256,37045314008291889780522,2436495720228595432264582240043,28337495925805704812333,232514868253280351973542705285462509235237336717580329740031440661599015573299,2297896001934901052658784933686,256320610767585522104309560,295012731672674566862411577,295010370201160965587343162,232515751690281195364877899466774237210647698211269132571051389826985125910331,28383162628572855129795161389991856357442715988382897197431166853730178882,422943086052008923906713102216891907283067784704223402313062192964,37487080986365644445531,28382919947911018481512121978755469848661946670627595054545562132928698207,36455018197933184128865,232514868293736730234257421946278795717885380510856420142928857574177137661795,6302361046496435012299457519088591562402618059175046322021,34831632655242214119271,2436495720228595419067758450540,27009258248725089687425,3464757987657644407761163402392821284465673623775570367924820099110790,422940875948161884524866199525117447820896405745639114728499746698,696982703574217583366856150860193460918155,46773628212527706754082531005969578700744889145229,696979375635865440794415236090394057906064,23041728512206245164304390127392658,25962752060549764262578405214033812,276876482834883922386098071,3109856503562993133419739551640,168822178809387606603971444087015479194,232514868293736730234257484804733600382052206085512746146384699047867122620315,295009779833293012843763612,3763492480381156550297638573981,696981374102783355926363648201103472465822,2416720116099134423836301367199,2268172147088005049414071228323,259947093583189105867265957,2476177510334664067738701993894,3050424501049752422387882268584,696981373615817302942164531988236096935850,2693894148418124077380078540717,2270449032992933821782380903406934020233142,28383108683992734109205743340644246809260376508649200760957173271583168441,4209143638755366494642367698874,34481304692310739782954165007095739,29856964820279730287453196325001149,301058541308287839143499711,307098446706524521676904385,229723062631075845329590210,301050571432054504695732163,305895130084535885419648965,23024275005885666858951,2436487257009826217531498338249,461828407020607583086942154,3050424501049698372593137063884,696975390548056228293004827296912768931792,3464762924170409116057972755237386319402125002066399092268228301723606,168167626293139806569753700024512583639,3050424501049698372587767830488,18243686561002328203015378067816971579464816604,1065681701128784267321395332142932783121537472054204387,388084079850297963568535524,422933242305866707402641222717996637335882800206642509622125926373,3423140386208716775,188758245887610907264672341348112570346,422945496385524513569774732298841156497123504854130018902917683180,3763488853161210035830299432942,261155133526676654541412336,222466703393909317098969074,422944692891970475126218503554873557957698666266449292417274648563,31288920883831541241845,24340010752750362402902629859858423,67798741600669224645452894423341996025,3763492480381408725489834432506,3723877189608053051911195858940,24339485792427016597706669793253374,5709622410003500568644954679645956426829535231]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18360665314510456086016930241376841426890898444688353577347802421917404988162579573822262160638400985973135538515314371764126579146858431883965802818603204798565675545566082143360147258155646879630480617084334607588211274260271427199777360051694642743605303791814139968923530209958999641274578880634629877918502839544987217534605109403066386283541992669047969620090154771357117036847315458362801366255852759973403034543107332055291900557739022772260227914346702789249632846370342419130455314925321592949502837578471784461417300534172406052815899886444678734338921868965281561017562507145230481325575911882479828041148719566048780894084306687473683591806519733787213354610006021361861736409785718591676418560083365741875678667997155288341493125572099380118804316473827458223312901907269377364349971185005702125147074167355747946804859159940102743677040413015183534871616198036692981376643464574927058743634656669710556517083843429080601330031174101303314558182712634022572511533003076415828399245419378775495055738200062094208455299115234067218190744026283689058489214976885731577245613838066511070468031757478244366250483042651929642001716357528806319101684633716212616408909245916679894878213385420917228680215941890765609662074662161381411041666943715149019248757526051193373252980093726219211477805038071717008550700550001541602791452903650588635202879011644727224156731070177617080083025371568994017664365684981625577116453978301391876033071974329416245106726277742746077254252128456309751774620364671609157459065707798454774380253251604384913442904483084221819660726333462044183877904076264747657313633864502210024321199635497458381044827386226351017327098889748305109594941858918953357594687784173458880964463082307878153585702730120065248787439144807075556299171775989963078647457830569117859673374450037923514228543013149029596573371308626362223456664535537246018277897146634194128776318008990140128495945870691529513678582840279538867693545829274518070311263638095213415928673362899476864296846210491821062216718166184608321116875881408167891882958207202288631967123557820567999605446694776437296650795612062913861727212351387644631366207777327052824494523957059037353657229007786019701223465997975606619050392589777007244759847377142565692959166991654646733268143739074589763609516317911479331431713272361420717898219974322098524845215845056765406298480468881488952296504334263655972169506805714067271987823881258826176053081801754360841413484335230254394012587257176361593595997444973779125622784611471285755484326912064643970109577385544813879501068979987262900177122933849863444722148110787791518413770919323112644960657047328421623131670287934068241827455481295817818086250614455286828745792100555205713696904332549795584224498039078102466944832736075546500801465615396953443245133509504094164514953309273606973874276738773488093920438268181527549601304920664673326905233031840788585363274504074659122040221049868216483848109277266016735312312357681509445952025254181096232003975992559781748003608198219698841728470205067332004361708285729050459563337898242645417814702757616841861611754197989759443367815123832189013733458129848674271681136298367956471176348064096534989122948844131312586078112193018378058151075013562870445365583668877562443728621641382614195722912151520786358483244983098502000086211805768580867357950002627812052180719473542403100176848162770586679733362917974309329940003196166551031660600896657779954630069339322634804263402601519236044897756243140781055325767120849547070788842743045623443177001344000014482466921859678454095799607348259925138195003345386780736128098401127842198025739453393699530989409306609032907754534742936872434646236801285899789658429947939347988942991017355957792565623230524836216138539995325520086141172552975166)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696975391846130435672271264922239427549184,2227012519653604516969650643044061765900289,295009779797257610433042435,85080895838114635599865756829499791365,1904761801062277799295961342117631807834208139053443396776795910162538906762254346,301058836456188616423282699,696941492232277942986023552320022304397327,696981374102783336583550101968689448753168,28558900518836120726619945607927826,25962752060549764298615998326020116,305895129976429699126925333,2456268905473147156973986945046,422933242305866707402641222723979136892405909495896554988625106968,3763492480381156539303864473625,51627593054915369555986477382567929063527799878035788549462042,308303093242002159461767195,64481527938966921497869624522338571712732813491945415402264621,3050406367162404153156858976303,28383337896205996949264681308391167650493519564888522564926490275743176753,232515972654035347132428230653615974279353526264288006792654635058263131330610,3050387024349290319090063022131,3050387024349290319090063153205,262368634679266714182948918,36306507388855183972410,301058097577522590191425595,23041778062448813709110373809428540,3464771155711644358243186014248151951821585369417408273103125208275026,25962742176372263129407868882032724,5665004573425161177170812983153790784528586842,188755243625473333767035448267299756123,422945496459108246601040473677082310727243610144177314136430385245,212689137054669062898731228599512733790,37487243005995965782112,29856974740725743968868964479965284,51628990831538268513202971495037123331285910845717653270992998,3464762924773918137974949585110570091202176556546920641888700379601007,301057360662648111432374384,4413800345921788023,85080490189924980418096507144166086776,36158464879360094443642,3723878398533872664338930374783,213351479115658648808232851994165287041,459410703171492704633395331,3179184781248305345582339823752,307094167260240339969448073,28383270468362135546144626144712387944030455536722414235869562381821974666,478752777568851908727478412,33832128924828120125821589575047310,3169263123504034417097611057296,31288488470082826967186,3763492480380742148762907875476,34481304692310739782947567937329314,34481304688683962324103680413309093,3783299521305122776650427078825,3723878398533818590357076351174,85080734083975374691255843334925359310,362693684952237913229596880,37487243005998113790162,37192960029470452226261,35422018535405181606103,3050406367162404153155515979992,232141061844209301687638239,37192095100816612956385,37193104045675904014564,37488324008449295554792,29518339688731844581609,37340443892473248225514,298631686324555234859129069,47815762257045511870702,3464757989264803248125347051413520424045688288260899059291604785731823,459410703171512495842433264,297430878387744801109088498,372357417537512892522469619,459410703171527889005484278,259946208121428378947197177,513811036672437910421018874,279289021235282238562310395,454574999820965605759785212,1267801730861713414372449491197,3464741531808209854711323411864240278008144023413807568960624939931902,4209143639198070324804252408063,3050430545678742395942117087488,2812711000024906160493820418306,2990941722028486155076035451139,1267792054142494204109090363654,10304553583165017636569135665092871,20528274684314353165447461222390024,23041778062452503310179474363816201,20608176124192823071773857920719114,3464734946776456800440154216387237159333542054275367548446956089415947,422944692891895644050000824632007321908680359764364556986341562636,5274040587752291319977939710023949,10385792185695245956060604315506959,19960248367116178744670220459284755,10142205168611741242949953351457044,85080896363065285472934564519535352085,84415876746671973370733302711711668502,85080734083947566003203784101304637719,85080734083962073113039159651401111834,70456386216586847059251190246918002971,61151628056164430698994070552520235294,1904773562742426525465749443049915646666954223792569317549670136076017106926606623,59819560017913150879960194246011722018,249922448552422045979533735536020298019,14317775398827192630992840816747663542198671652,5575817938813371564616359048522071755047770405,15165187374844729088185377777553111263779952934,128617809089700860333219428829049656055407378110763,1248182324174529051580930222212465619796093981994129708,4961077789709088819756410569849516814822457746616255908024007530780973,15416443847322498311695915800860975,37045548195469024041265,56249648879454869873399445644853802684448385757524841507985715,28383068265468511086011142615416198579939153641061062656139787217984198966,1881890118967272017599482239287,422940875948161884524866199525118096887715492467761422267294587192,37488323869906533652795,2080014525801965732132583763304575209904444,307103759981406268281624893,461847149182795861154797887,28383337843539404889643998010272486477450330251801862885915352326269737280,422940675399731279184615457126759413780769172522549911307435809089,280504588657422124186736962,10304702164991035156725125017770307,430393531643407235837729093,25962752021863695295038106232691014,379621450422038109479049545,307088411101351443051354442,1851340786573205404646491160354512563902799,372367009952535204732901713,232515751690282841472380266271091704612338309923653110016547961433347038026068,2525695107773648283055474547029,2525695110135119790055116446038,37340209683300512242008,24421288964529243791253746905586016,3763488852275622205095306238305,23041778062448813961316353404705122,3763488851832612035582506211684,3763488851832612105955277445478,10304424795087642664599623622662508,302263925118853128749947245,28383337879748340028123023580428995908496253544836655149340924051138713966,3050424501787622185336264333680,36601799341020408355186,23319278795876943829364,22433835080338885351798,307103760629918017554520440,37487243104964090763647,23319422911065019685249,275666374730075200696228226,232513763771632351170200998410613564580700646142849059875700049924187317770628,308312981777786339131890053,2832519253416520878227651762567,2971186667866800910915966474634,422944692891895644050000824628019637960939693402785304602272504204,422944692622239287312409049727098556593094638159054185513568606609,297422760703314519340652947,2466199027616472814692344633748,85078462147038648756967722251363064215,17526131376891973987564163433011613,51629113479077138692101325146711352825992908650210942829107691,275658110210392615006804460,28383337896203586493107551874264103977711244881558772629055363414098352622,28383418780979297731066778936354740226080630045830868239550297344524589565,15603905009700265593634063313223334689673106223006533810724113018509620475167620209151]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5065670257526415362934179935590397885821702637876936721300719642264005951105652600412512348047729336434103792871119701293246295977474902166542097618686786586623897330212556715119361599490944410350656691191844267245516198198558628639579794383510824812032421487412064364283715508303961893353289700966695855691069280626168416884068961256153696328698842114000653949213707899319312747947937201217575118028666438014444280969432491088160946009277873109514912126095832833801069125444675098037000094256728691257016747551964806243850037668964178937248353134837587668229071225045552572912866605774582211877542634807063254522058664863818617960554152766013595318801400325661371606625103752959624468791793203749926803267200304940918251968552264819729698499708035630818031394312638210108044797189774510363740003066685796178895287205280936924150212796270507380233029030265329176090918361552398208706953558575666809330954022060896342377838947166434892855658761987562315630276788474511388581660605049554705515544442596572791766572756581757253334466395791171429890004072970921073905649646950246929229031683161272579347595149777441004254208473627942327582570364996765551237407028506582291960899550037546374343766868118013645709077824586700433807716385651831445835719423114809669541796168643822707073421373994676254407272612216078003038233380438768092185088344445151608233334169634868533413018795838865782745945745048267979800346671303178334746944812815321523940953154991227103142632946866381897160989736811758284697014849890164389595483210673858306454497545988988458462326814490816951934966560540628261822607731713859288429236723551955234068027636258339213195718055986238387903295336419124587545073081012628634997438377524068341219144977460447184478231004476526730576258039483670961921461951563760123449573072181558392615646061159728266581628748375415208489609285309099029502780656274408568525811161917410441563664543082732730009387806407167873209303426757561298502406136958704264149232274629336952506525175580221765180515512536709184928920507048722321901747063555338027645675955400101594695491045703806478337094450834920752443899775521892666297244847645930222586781776580859406643143355712050152695682400142768118712482782846491276658413417335382364447185111272729039702738964960695661225603445574173182387642020225809093077457990484463043298576814201574884609468617663751461855025761869654376659297166346520683163481713399814690630769855242572807130482512035371943249337752658818451051315306051600528287135528906492780613762033602138092007981441117427431041602740727080126994118752321744174792836100329176764409782261548312450392325357410564178108832633334911252899551957626658305496864747387163878138533028612995057068591680120419139705279373791826201955392955536812270019970298790126648340345725921218381750848538245865806407706812408259077359237306416028186965566967217838523898974339270958665320244220569404482702155055416396359956100316665756353716602428691525802540707295568789778252564035006264030611218642230948172373984662869409207595135610080426121525912280138469043022233676270379386288925313983392436910361961306861679575393329535611054895395258540748229659895426190867722476705250060367379472680708642355636475055324946953685834383873073997665339996455873329318555501705970940060495732175574612109656935526992907880329486970881366136922298344504269858740613216449135782045721068198717243154200075188445460503722587637901797304272730476880782253312640040662232626410106139417559289836325288825479369444385757095827323695344176314177424119026902628965814356773513472042599464)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [233954512812614968377731549935530973781,225993748123297664182642430146966755926,6302367043037652980994130908807434807951174416587807955544,2297839181240535336186712070745,279289021235262444668557916,3496097423040212474247213226591,30830500685095895032000235791358562,85080896392756504340539633194451147375,3763488853161210035821708483188,85080895838114635599865763428180499062,769322778442387607116864133977835332223751203009698601,162184639830051325739460424228714715946,28382973848057896360426175886546407083850829459546991755473470293718506283,8276074915343749957855447611546413,7061745375082158894,1747775317402283200554601264791981019765557,301050571432061099081243446,29856974723799454220641849069542206,85080409446566170472139975737039690560,3723878398533872686337485445954,3644650234838854561046080101188,3109815400085126236027799542597,3109815400085126236027799640902,127825671862582220275835734088965924769613476323506324664197483142051907376338538403994460,3050387024349236269293706845022,2773169452988929417928004311906,28383337879747937925810035869693530722793400591574417582470833679017352036,3783299521305122741461758974822,2139420334093258508216234679143,10304583293725074879822016734468969,295010370147117773816503147,4209143639198070324807473797996,1531978879875396119094146993417941342888363258903208376112858837981578337363400246929286896493,1904750943344854154963136152887308102320825794448137056335153708485660468372970352,3464771155711570774510154748506773710667355249312118225807891695573874,2080014525801965701904715870424972638722933,15603942083074121267657358353863019675114075634741562326736326466603230143594580319095,1257864358263297914518566247291,2822606057120726298712267987836,1904750941136214439210828156559948666252449429330446731660229696817308448336255869,5298052459765305891951936961022462728507717990244757919054707317414782,5244132566431004612362602930848423467160443701399676774092500096916351,5405892246433908451130605021370541251202266567934920208979121758411648,5459812139768209730719939051544580512549540856780001353941328978910081,5500252059768935690411939574175109959290539697652341126400303529630594,5338492379766031851643937483652992175248716831117097691513681868135299,5244132566431004612362602930848423467890986825638205687829819232263044,5298052459765305891951936961022462729238261114483286832792026452761477,5513732033102511010309273081718619773896815145625082498903536199408518,5351972353099607171541270991196501989854992279089839064016914537913223,2379065194834043085583503794064944932453313349291686157992722868099771063146322824,232513542619166801661478046459456988093372570026541054838796121272880571030409,3031252380973716831506392039712236174039470408611188531299737731315860104372493194,1904750941136214439210828156559950127754108538305172393960382495801986893454908299,207399393302590817647480412581482829415377844197012194480377107813572060296706314561788812,100622612332069116287258829789308137059538898494064122109765175329547253316551002895095703464631737229,21371262565424155994553291803215309829927204233849807713430005264866385839263574072206,1904750941136214439210828156559950127977154109891753229771984130900398234256219023,651671433076908185015129087359985207758374415294348595322364009360,2505875979804860972505930308498,15603719709787868686015104258882411404918657032324279126357815951711666484479315352468,56377825827973983312789,308303093241988962637880214,658851137381501042017714165458304762813363,10385792160306032856728919042071477,28558900489821458171881489800272823,5174273821584839267129660755574919706605919161,25962752079892577376419072032873402,10385851610443909113157687534590913,32765309057824266591171,2466271568626570575576516303813,23024130890697591004103,1904750941136214439210828156601856860951984501016147354291725580042928037118024649,7700179565895803602597160531975787409164541011238652615627,422944693161614860704032781737061727666940634382950465927648811985,85080896283817785163665322033730821074,23319494968659057613780,2466273990020326920764349258709,15603719709787868686015104258882441337203163433447764903350044689476408270377537706966,643803781651498107510304054231,411052931922660649335397336,3464772793180407932646384353179297336871291855838515528191997013040107,12549970983939245007619252170079775480941471816934352266297882789511379134695583608947031454915564,5709649632595450639765904421608069172983700462,1822439979614915722181572041711,1822468994720084232015351913456,28383418721733901784239180255869421675507332439337522064217001907226844155,10385792160306032874743317551553533,18778904453747380635329436686745778857739688959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4986016425191280870420241605862753707523834743879653695658238215592238641479431314801820047801492597747888437761937307876992589408550722541378925311069157929107519633041587912668430081619137400768906289312258676556536997351314892294688336102993680578336786961467468333231825306372114955639245218597109427166124342500839590036019382300818461973045398669208694339416344629795743418431826885895901459584795442426532150655166718455021704650459409385867900098515083481253459527077920258863534815668923242139236020284178890003468707374651773888836324864859418759916837838874669513665179057867188035751031676201053724207281890563432659200681310761777526546665219627325590540202928928479355812417252570795736367211780702792556928863872600425656202531573239093770418043519620739664728830248578231953574728655742667066869271134400734140658304848442372818097256722897654208845595987300453592050083605981025645371510895922992381644643232916553370690292082677549338733043513685412019729772152386144149262562498911278857874291689055635444004910671109126323991924468261008205519269797944676250506057033774563471698586008542668573600405252637008224415565317282019020720760398877104335827729788964942455772618742871480185692159054507862762084185667151237452221706847587860317430609619299586056156146497170324435261965100584789521069384409146820613629654942489580199793765915853833384779716416248587418891967830931507648893120229807507458306421670648217571416975482687788993020700163580024703110057193817536611072196269098141425765151590936251607397434517926432413254697631289236517081676898968365377575763136779696232792788057819561656491142022189713635680840700636239237275363649676808751367370277007196275723944324028620778037305963626555609033896218624039834471061737613776556638265140691069675740894645807096097141285858619298575584451586055547051577899441926484397770287864260009273473962147959665971792687742303286869977842854522665964561667990524837359580981264929771334152374047056032308580672212767392210293372166405920052957120904821065568055371092151180846204515250541771436778943679304423190948281219385883041494381623922580014039381044855810803448575062834256019945384049876427469746461677107745223695071313017047433149452861618170608984914725275173549450725354120855895129772559242314946024463655781034586939121871024302651384598019615507050386728773402775611084546779723963260317693517846444853602128345575936385384617183219654056604824162044264472573374335601366067535481485111807208909374527052202040444527571125833326542490372163098678802457372357765510858081209384394575074444071353083442608372869095810561379565092751880283762686683837349694617945098540766726873729560133691562174988397177352447981680022351213333603594817750787952984243537130824574599118355306528020975617633193103082038765147382723474673272514902337472993987425192193810286683687189103622846927917197741575483090135959236546003461520385949482298195411887261398763085220501471139077387093535794613975539512292657729558063977785651779531957127449183166514402734134970174744946791421014942152472689037401444580023297820829845509908703582098868669799860752374795051943672981166197814615772849454600843954400)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5351972353099607171541270991196501989854992279089839064041107820321797,3464772793180407932646383996340151571027646496056065903004233839844359,162184315222353895374032518914072779793,411066804432659228805176342,3549170796561996823,3070215825937757376390993779737,513810151120622790387407898,27156904261108635737116,14051836868571134909303251807230241811521498434216373745166896420011377379385096495681926672292894,3763492480381300654490329717792,28558900509164714169720502517013543,9024387426292149115675112204876121785485342576423749033003,1904750941136214439210828156559946838795436371939952234791167054987279125734104109,28383000808003759968442144343195416772677791038859531022714495925561269294,1822452069758609631605758139439,3464741531808234437498432070750140837135046587478229932458485195643956,25962752060549764262578406019603515,3763492480381408787072150281276,1881890118967272017603240434749,232510008898077298225668258041510664116338315940854604442434881143569166801993,422945898487747696754375028839325732803177776689993941374287125582,304685907117057158766304335,304671740017608549830663248,3050424501049752415786249100377,422944692965566178952020213026192638086203189838515205344203283548,307090181988747334795697245,3119763659953011008935938628706,188614860271737043738827875,30992789678531565876379096182627428,1604554069186609381551642418277,37486918606071883734123,256315297042486765380738156,307089590593983898610048109,28383230039961269323250857201633182644270706042996727420180909264576355438,252573928583552974767834476055115996272,15603719709787868686015104259299250190207524800700390376413106300690967473715115727990,2456294297195670428757219089527,2466271567593498765285663087736,15603764192947938117968419654102001536095637611423689500556150305045168895763993238651,256315297474860923352915068,20609344882262342339394971699518589,35126762546024131370112,31731696813386354171009,36750166096499361029250,422942081519556867030190846174833369244698959218668455530599980163,308307963849053923833486468,308310325320560923475385477,301049538270257989645081734,221258367852090647583956103,301054999191141123334380680,3464762924773918203826559743028426093257791250649501090586697196280969,425564321925098646422985866,3464731655767857094489463715462414512542773863713305350845441896782987,1257880076069948437562737532044,2812717047605735539791866272909,51628990831530229986572366288086831287677608637730083984284814,28383270470005229671921419222545374098185828848100974403729909460057365647,1257864354426267012416873897104,3169263123504034425896656477329,1257893374253856096694876150930,28383081722400562401244742631161909388249363273273912941895551933371292819,1267801728500530172937626360980,10385802025136883935279261779664021,10304672454427731124352693495110806,10385831759876785952599403114962071,10385831787685474004658636735683736,232516303910900047014916610448262679907567103808153428102815060663607921908889,7302192384999163925776390898785434,10385792168770284481455795869621403,10385851542738455350496855082736796,26043881727983312981501561618963613,10385831759877228674463770556144798,253908023169185266345754480522927447199,3464721778320771480522722698154860809749989444754110528923227688705184,249922448483093774197918239283424664737,83086648671658893655237433166733810851,691528878591938620259518656872487829773476,658861771611115532760543810088627452714149,1257893376615147437720800992435,422944692965572178781884491000638575144025646656092894772277451957,1257893374253964196285978582199,9817646992405739255553899744894137,2379065194834043085583503794064942374290143021167070592223387499993783102850931901,307090182457185464495021248,232513542619166801661478046455071635627830429171788568884086768535607795981511,3464762915934704510676335047906775018698723142481425689560169502383305,422945898487747696754419706559619367737250017640437230033694006476,307095494650952598994853069,307103759981399656179080399,232513542619166801661478046455072037106586195055145661558222779152742484221136,3109852884902137712962876284113,696982702600533162113296851814684260572371,28383418766170962065828690722747353965977391536620172280143787298381012183,232516304018749703697339327416183049754630844392953907236335226323280015563997,1904778086202304035727289660014803357959511242597722217028137490886107450351983841,22717259503954093552173531802115299,168830454290045789511518027702634716388,3723878398533872721526152502502,24989077562165677968304131447332123,308310325320560923475483941,232139437972073337234857278,25477222188478531118244926640790847,703364066774937713185343303005063386186709587996224614421488740341285095672587654542890384812417087872437,1154365406816361721166890471807738401168825,422942282264149897679899516081279154049874469681757399450664738276,180784176036588914836150370941794524646,422945697399953503432052895837098589385650574402947084889189948904,30911600540405596837377003892940266,2367221859996695764190116355564,259947093583189105867464173,166173459780896683451999504693614681582,232513542619166801661478046455071858673376759203571696170671898941369226501616,222469359995307095705198065,70455412472758985807693058785398693362,2297893584083135722607916260852,696981374102595161235098365202054435610103,1901671768758992858270928641528,24340010752750362258767647353642490,299847253584602912997940732,116206272989726243139198489918388938124332268146182209718992253211942921706228007543311915721578192383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1241736393339243531353597910623328458277212139908210526161571866404152752635808858389961456026597279361707227874068686751380417280577922765356842346322752857191240358023964671585482419022319757681019315064190287259810678036713922522934459784329507255453717197748249298786411398310051475385944946581459245231925464056950570684920106443302902157807092965738256873693624644624225596334083180747364206018448635964246944207483418017776718939230842145746296537050055634455515164590277821562994677285578478788596411310768126368715549885369252664430414212170475602658092715032860471442893265354369114199999275310282553452303083261950867971294108595133566413386479776527898786449016627628266283669073169713354067541351049622334299074047078708061410980609340236810433409205774093975427953486728541306165988186646303396681449972699901797063499196089945611240132289607807587352102164098067763050928950800193271554382176972930938529751764729889090454256605750238351292205653969828858734567597504465130321962433693395972363085424526722916362714221824641626395507022867369917974209744487684398690924291622459795932637568171166433386818821785160806982900908513508300825941634231680134786047808747390464547718054967075124743672652306775762991249270296687606607199063667924327938340420935522484843947522021773352093670358941356342807984702818260938372574843255788675685424184301799518243848865208369821639541622348076900939884261114198862270565137866483169571571004425786093450691969092011950376605103471281721351776120853510779116157236777452993755220567021463503707247260964334914766701076183881344982565816385496014892681036938710590335589403388566665723273438346814133484754545383777419428267283556977873334897449371819846176381757970812570244819114027422940272287685164450059700460068892047157457651796168220632367553560493658375212475311305214863307489671769471734679871408436751479386637402940819758142886148030157992850126638343780592203139344002603013251792752236158418929239362281774362931868250473615611091715245081103206054619298701879114770894882009629989116133602120351542763045907530579830670391593759093301177864695764640317435507613362616365757671814677941963542813036076095602488894590120684695274379317523654589462642651441209028553299073992417255969677979379771164236622226652261701678023127507837821110272473929815101409789170667213976322414283106079555469209060110714019502488209620496574506839524432657839326995513239536539836768488175474873413947847104331982772600539566286754635140804194331754628851308177449132148472839124189470670908276815618896980329908028930813443671389637155227978759621383775589502992937837277573602001302729559204163678688090292852587347192219830230710327525447697172672128753114687411085089380488413911456828350940461513028471032530621890973382128589323504691985419764345700034013032942404365388986083299201611785921006430908343007841500923643943107502481324177017871179132155839018648354539041190233348431907552681795335060445419853373471678621828806804919323940964088801811744399287547762787804936679582867032287100636775518119792998368512674725060183864330178266928219862781253247033939318521437787672900283844912338393395422684953560880481726801752237000034449807884962718980049258957641108348222917749469746579418913368654892125822665713019832663034748846468026729176832127286565925551297898819393863583364802524607364269704755532587853300824)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [422944692965566178952020213026191989019361133525820219851089026560,51628990840509696046333433816800074402488208791408268492840473,2456305175609171186197741608492,299841940597955952402439728,232516966586385831354137095971668804268225096058222552494859088675914279984700,232513542619166801661478046455071635627825778253066605521760996855410285747870,2525695110135119783458046680741,24340010752750362510993420037791451,3464762924773967288593620781819829123365890873824684647801360152436508,51628377710592321761291069270927175817657721411831552160472862,307095495119478693920677663,25556955328969462736430255114952480,84415146451135746683986877026793561889,86131575523959829179076584295521657838928250159483247554874889672710977817256483807772455431308255026,85080896363065285325252525538802048819,1851258378738001190287354331261382043541314,2416739461273719729719708131139,609280842778633339581025360484468660355038822393165151265673134864792424358493368981019539793026562072392,2080014525801965721247528984259043729514332,17039478995369703277633757246130580112525827933,1499386304254044341713851862403391292458650355234741940564625478420064718352412194418981019497,18824027328157957710566546867756906,3464772800412413787488792441572681844527246002760547092115519874441070,1904778086202250097724968116887639214006201424518671079316951013745302297816506283,2297839181092961383599183142829,232516303964806768880008800674992028611532099040229727160069442927694957682649,15603905024176264909628092567659169617690735594419126128163378175918753114485612257245,173989768203267674424487300060625250126637112975987997705356501305895277211681988813633712986524138220498076768385941043105767423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1946429649615301746993061102559481990835300586282926358769255494251027165142010599192784172190223228704756202851938562559173233807993174632365629067113462675920253488609454740479820037906322061339023976655729872800665453120564861097700164401889729173815775063590277045596273420262956273996970287097039118806907305762721045902702354513577118766506155469593253520643331738230154566488392624794625929611827678613280501719581465935679705482505144680808913974376966546260521812212838739547269007177422638506066857473889158715591475949953855333307558163290551710733185560225421657146705387125449989287356011062191295121573103688183739393951331568628853477936885801793566813586648298907829795243208943773002738944680880145946788214273096983796825140834838661838287765153833864693816551742754818131887363422741345746251355746481849814396442932860892935892780574400235761142642509411904217010225263192528815888717325691663853812267634135946364800227771132066916511176286772322924285516071031164392902749148319126513942109304738593969564085237169603439767735150566472993493154503051811137690911962103918503315612090162810408637318303399293247839209137214658250984612687283756270387196815682089589864030272485722729763091792545672388439179550414626174827999077289151797733994707105718867969218539358323074220965468657704225493036030754950873871134629037391320032444765035881312281803208451097032723866523535374726759232891721836620474955578476532600915033252100159578195262440883474168210822752021937280192280319831107244839311482209466407740189132902063912985316800872755407316567516345179994315119728827455723669927919415418877672653493222343387692305027360643936878912343244919221218782641391561580296746355305471758355134066304572299103285452064989293733950010803098012370544812281294236878538297743754799567130007254900338717395042691465716379710399252302971263057571030635448400876652161314733989587733364483143586700660943409636072310559758950010488104865664955812329792923653214563830665035996383122134563018841377708797321699298665934146407946704953263567023494181787193063202271360352202789106143935778150070788302947942446471451730671979078247812862043851074011538572148725975125672786750712873378431000143014735948786540352821558522528769067296564574700960368116471552456263509697740403412842055089573621307036495378576049971505788291346799215883296755070296761945300292345653871923747457244202360796142569853125756848383552923879409997098591851527330210470798339174638682309565856284285066719383219804565347221798286127191380252409286297864727040656543717410526589258497605896198285046754377923505663888660974636008189490334292498836183687814248819916557988889472358350683681620056597571606816017458370033138406600909189346306730104518035315339084597109509447766789489193759111549017689916369470903755001688504294512261947803021536540907443341813655061874866567962913098377490802)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1257883703437594990024479645726,29856974723800339592255804840255523,18824027328157957710540156440846372,1047147903898273548499646333656808855712685577606423260247043190839773547843767490461342834866,3783299521305122776650426032308,33507798548936882687172607150039227,2080014525801965701908995551081076813111485,1306838495002627783661404677102453683691714,12133042793893494673844923473066356216504131779,28383270468362135546159591921478656389912212014423456280490729807600328949,6302292201000039277501351229361213007332217902252818866492,328834907061401578908131646,37634672962157171810624,3464754695844668424359660651617695419656623663507449599482138925113682,25962752060549764262578406019735891,232516745797930578118832131342643569102987395737038842864936657566475367129432,696941492394576847198220270895220669948250,301058836564314606005330267,24340010715273661994849125444526429,297423793991242609478181215,3723878398533818643129607954785,379619974628471217819820386,213349856354515998466567698872810676585,2047347418577496177410013833326671870894443,3723878398533656460770491015532,308310325320554328553398638,168167626293144642125332160143993217391,29856974723799454148540266781778289,425570225441701368663875954,256320610803686895212601716,20284846164661863190820631143326070,3179143669062061910571241382264,19797890041791246993900453969011065,23285474029140240721545706242744701,422944090486405224929802271433522196207422524730974741729648222590,1219710258334838891068355997659837873004929,90621665850118035668062330993470187034183054696839,63079871213364875992177268897201273710918447224186631814226317,34481304692310592136937383686119823,256944621566795949745242918133561216391031833671413739629152536224089698869651,102316889934804753778276327811205780566980180451733,23041778061239887655308564011524508,232516193321132989542671669877256421751991885516743137918160647234192170426798,232516193321132989542671669877256421751991885516743137918160647234191364989367,46299187380310221664293658090443721867676039041166923927161865337016357951306180987337919067094972351156874060268,238302829816369426480962467647871974005152389107980081637723253005555889018924977008308813291970644508333960356213959830882361855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 80078960577953124147343943101141594335332989094438853452997831541725906577220872651197786182180348320063689414627719369722914185848510739845579092800382514565311228493296884962194719455144264294390924918627669778985911302045741177194352987864805881185290108652310650403057061041143489933239820836628127017824245054074592202046383396195011232745462308065211070005237332488126458288136838295786002438593179905547778601079331843490623585735871762679986602119317420761697231109183431058893088264711512813670612543288254676285212556734442594575636628127887931122086921993982291031129659147994541799694010132512736136232266634845125471246652100422426288592596812002306407786966114934818980318013699469112782927141884482784883195836654008161328634560938247248699568438540986280934927181515650585843134851158656977152059570653661598259750452892009495801498683961813248122153767256176915603556570884962296723827525781810959811455528146330991274492774290970211575682613094471714409754556437105938100152932219607997754040155783556523799726746733922848599863750947614798683796685377452192808982969359915169281030461839870593926083642541536792767276321422154905510656666065512126289533462811168444471773056212613986617042851679723723876183465271111641255772092675951292560596453634528191262260865055203694425532522310670319113951908869327452777847370773333452700832360876725867344590106623689333757573242703332113078439504116752010976769730650502249308387482131530382355347012327540297455022336345125282736881955139664452736342549143862979300000847784058555942087140150256636400922507506794372703793809652650503488815313412072832234815073679479179918468579915125922686320027660973262833581297577542832624704256600038228690951418456402249671369344570738171923693675303905742483295961864937972012751428831466276446668152499213823096680445514759099104929850133694024630888338191214618449673090147864360512546676353936435396288815994801618975923205871130526647092846965007940064185489471461581227107333320860581448625025933947325346521809463795509223281061810869266276789877209153320091799742846465071372951383241346117466878638401535072111500012708034240707171953976353659783844193242812077437521877658114522774144673515684517972928745703911330635250777509343641333487391944841099308800889243635924063319959703084149405059747586666403727658729780378939243242242040647641434102488741017420705589010136611208610522874159404885401308472335660032870685752911595101807355986130852195263920910575215056813995535308212639789786848700984978957299324115599021614954470870581405471215629799939616323600735742495477220052485152845006492015145853844712062397345561363980667562742145380560386389341354257234089813239094327578694765014745706318923406580229007640736010009558612319363502947553585932232518606385133319157722425330143657054621706091921119693756052695467744513917367759801700965717041261009386756088245860526517755791501980641008492743112)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51628966284663177953067429965473871645185585225575503530205886,2466271569954772120498770584255,279289906697023172663288513,166173459780907564964967657078699664070,631607277945756658586032111525663819473610,3060294170850177880286506001099,696981373615817339209939120385329359102669,12133042815827785082950561706269047261133054675,28383000808003759968442144343195416772677791038859531022714491523756663509,232516966586384185849579774765626916962431429254118265206538730667325915079384,379621450331966111025308380,3464731658780890447403724336325327169234699981503402486212348733727473,25962682755250377431154673724072691,46773449806549502104435078530350984275945426690833,10385831774383895787981550281204665,769322778442387607116864133977835332223751203009569781,459410260233473144847770614,2832502324618123503888059147258,10385376173763369764460298434421759]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 28076524284303806725682144919100110739021989320511150048158003483112543387043202733758827740487225790316634956401754721442251559710526326435503303696214366115618719746529479446288408689136561589840554211673228165351518318206459612142458462148912242164686902543698305921150917712958251624144726197128701765156111067398648364717966645597122051391822714751262266924585270266465393395413469915074161321783124749493440503116112466144166971669974764161220711583967377531851316071535671542357427385691436706113490879528518528163097501311419733641557541474081987887454388162221570917308330874941450822155264817918283418519482752280012933421637276732193981604346068942587356334211776368875301362992018408485692520598024394615868332984325021932248392292786742184308449110268756151968783887018616711525529104187799908054862306564843694181825511063214830953242626507915084895043075039571914121904097723608013686135310735251906028593595303143941029623184487238332425488178483771690744998633864239548569735432544842766394935128546239947212989278481297432885393922529446776101044822283978893075978149862178923817193235530738633154711456980548559912842210585289121867575520059620306446307597751089347499704438429400126256096037890933101386600242630648442451481411604133563331115365023401053855939175174120889727492243011475101739382993101885654928228903975927977870502796118297030173413743409712962375562595892983835121087680395367802755934800662296210458607882486906042783872614568556643519748914842179871784169818529028038301073850298478479923597297330649709098016555188116678375385499702829702316844741788413437205401098398013637941677421760564092308891285564325709159365772728339220825439381583598124581892192885415425464579790094886365573453467533166531720628398574518945804535158268395500347398456717011702544849727659772629146437360873825072526772411228432341047988754923463870137887479278026806134758031327994114870998251607806607758624261868120939067117745162979839217013652026589129252484797731447497127090898425729686651713852674081269476832280775106099868853694409665968261255190011276888149438047256831178090335989219961232764800239933384211751676785515271884856023306176712993597099563455656620172341415868804809859235836096051904341625642281309569495626201395353845259637216792819753147642618299179959591647578313792949757915406366190064563744671438069951417465216530589004043170348489996143090090166612962585073497243853677253080105443345070191094126107311288070924915349190887851935725577264600629504920105549911417846790749972736834406817185329195090828114636472253466808257014814795384309414710045850215683772828908077595988601383097579798894807078314271342907533694728296641419517004563318887553659294953415702434192942568940685503956484714675628208372000195919531619405236498343925258944187996274714785776097152682115302099301632812227723800976367199742216216)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37192960029470448067652,290170534095339424681731141,232141652194122239212692550,167502525477800362327216208232658150472,659898955863514215225903933272771148828401680656118189572646642764,673062992322083863563143686733229952868263567581186828479435514957,370025925411830667908495122035185079838802540113670475012175016029768079156302,28383000808003759968442144342660111770973284755979772098243444691482354768,653316937634229391057284056542541746808470737193583870122205553745,28383000808003759968442144342660111770975394186009346787608248112256820306,34978377824552023925843,1306838495002627783660961901197088123167828,232513542619166801661478046455071635595146041496576200536031134642001846346839,769322778442387607116864133977835332584052369487471806,3464731655566474902495696121968006517120253878832048096803962662331592,2466273990020272877568820815049,696969406425897053925368457537443566363851,3109777922941762106782305297612,28383000808003759968442144342660138998217127104725062840808887412949394637,232513542619166801661478046455072037079358952267402970567825013180263305454798,671417487764762657520988717550672602412844377338540694724746323151,653316937634229391057284056542541746858034282816571316227911623888,640152901175659742720044303082082942818172395891502677321122751697,659898955863514215225903933272771148877965226279105635681306059987,640152901175659742720044303082082942857786477739002714070638306517,646734919404944566888664179812312344877717421201537033524032742614,422939670205172299868496423113277804444383625598779201952597583064,28383000808003759968442144342660160776288934602954464180642714998907479257,35450833958894656383745428831352924917491421418875692002410015979289224411,1499393766106204931248110976655902520709319390268089103212427280961030528355960563753514312925,318456628403427541174788650918235031216251913217452283403724168157431860307167,79549735483021018678604624921873194306442189330919730489763040,422939670205172299868496423114607032440168541471628948220867945699,3464721778320771480522722698122193702525648670859197449832025880569061,22342597011537020530013022756627072281519328880827753850290558910668518362586285516007,9078992050567766123727341897554228609130364990132527817274225759283711337772087977526982823421161,3464721778320771480522722698078626925167805666414015542924205225026794,3464721778320771480522722698078632907667550370918894731334131448718571,422939670205172299868496423113277804444383625598779201952060253421,2416734624242149630103517406447,34156746505225290970786595963872496,232513542619166801661478046460187605069455206586071731904274507151234016879857,3109777922941762106782305395954,79549735483021018678604624921873095266403343474240800993748220,3109834742898240070094595466494,10385792149422749001145461331371431,290413231791265025095642552986443473178091275865773774145298620931055465309613,162184639830034396645680959728705971669,25962603507745049944881226211927510,526613086720496525811351429487623088651431543417280555698717992407,51628377770457621212701550242441410179054904555780381127124451,380875801507918302770307385025578276296302694698036140922717082059851395016164,2786653348949396093474473661295526367918434077915473533310029463767177353112987113,3050356800613450082207563687403,3464769509403421807578432207407155545583987056619725382469558654641645,1904778086644083201788955844030508838944223055279055935843172652401338671257003519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 274445377199300677142970549943331734283554087232210646153848610571327595227713330055811045267075607544039647256875692185195109218618723872875928547225965384454612667767660624981055691543568499777292427493226143469548031913879076956850138383646983064846075707899868101057238179665582151712209356158643960444220379357602826500976084143625477156797205634804119580738387143911019623763751616907266406671856188813567024905898338391969698305707902857500689219900651941577634170724875659364253418006739726201540758335376596424774045896678804678778593342713807717423425583320720693988489546733579919493456398555334207550743800732099462858329818986076791386575693021381297098507523489034612717203563890266647128343413614007774022746394021146270911371609102623206827975577939736742124310507012114746469690433542485614702296166203771112808563872043836244066070278583887872198176150537825529610797185883974477735695880859375902024493274557028465819370966736306646638860725004207062069990924120573280445150396893081446024873781352448441828368534941260024880281039895285937037560888353967458416705358026739494037679517503129084319738245617072771290537232806576913077381965762359225836938058072677378622862462991979778068052269812626297248637037355615330946955387195745494071518215416088031668965202769235797010427271740825062031235738158599632735537627637461531063080787158855398081681608936173938703728184780861386295061803532735793851813252059908240337587642274307438571120951523808359530988479158552686495240662000170992663097605741549167793158858631880199375614228020564081443917889044812456935413308799983929313675969958456469895562236521535975937590034791055293741469500937365636067579479187565935534993680555772969419084475011817394761593275122162856321440251823317776630282959091097857756141638899637809587316984924994503860121408245771586429689663807619700376246096892509293542771752387441259229334394181519713660034246517741514886561936681930355150308047601398748514669174904841854302316979707465900964506041951332597273310697361495447175395956112967087032350007837918102772732085434215619268113849875687673918038438903171344286048463645787001557464654043713704195022083427668345693313584622490284498674435907813072163811458496769463127946650280707218567492546899839284197830258738717276877683873641381379303921115271444059097293285488911107331494599073142652059021085271148601134468800632117293881878369279010367411685743635870888735559008574944812238812191492479630597061704198860317117095470176183429842532837191962122231524552662452704367077763881015915182288641178266930159752375516010097174492144055907127665873092736958394352577337124682815650564377200437038843102999031266730757645435704284793772459844143303385889403034812328886045376328876119401587705291738585590205353922026191565368727378933886000418295258379124081558767254898838988041050180434632347124250510211684008142889897143103948543858898805641790808444927817487876352942526256598594461119753300713657155877675729921416955923074775018467587090490585289883067887318969047501989932620382728315529007904802238038)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [75110144357079076757814538012160075457,35450833958894656383745428831352963034434726651042413412693516844882765560,37340443892466804991754,422945697718682639628744920158435069628591043897805988513342465908,422945697007493948034235042748729103127671497482435970736107988854,28383000808003759968442144342660160776287798619649559608579783095836878712,603951800914593209792634981065821231748166288695063957076968908665,28337045515256036632444,297422908529495077502527358,127827493537130696695003727861045399758224078113560500915330396954782557330652819138979714,3783299521305050683868794791811,24339961177118580614623372737947524,51628524896018778315439278044185372545439614552594245850933125,51628524896018778315439278044185372528514653077989437405046662,51628524896018778315439278044185441880962146910421302774245255,422944491951146180248082534487929381345148078606885018496786671496,51628794666128207604061714160085525437875292261168189204244362,51629137998992638763961795512613004492572312852284452195706763,301053966119330832481167244,308310325320554326405621645,454573966659204268369422222,301058836402119036642305935,379611415068972046080714640,2971192714266678324347779590033,4090307440055771812398194141074,10385851606819492837555239128573843,20528215268028023045654385540900757,22068380863841420268078161786578838,77100497796108037216498384104569218968,28383418772751975811716281099319692012015393039836108994855154778865870745,85079273245348761317871070309357365146,2727367799259890201417605316971077793365295027740279077109141486847077040310888347,1904750941136214439210828156604855131650193611869041730910426178439455340753856414,209388686248229964216101941574070186374480669798492715959245977576338056762903860098148259,232513542619166801661478046455072037079360947245211585746127912631899797989284,301058836456188620181383077,301057655846588686485727142,26043228021892487421968038851880873,696973394109864600422990007352034413651884,3763488851832612033385630967725,422939670205172299868496455802985393842625017408934445646660151281,10304583255039596334212659381970935,1434201153011340786953261600374291190961703409376424522980818871021663784662350424068478609401,11107018045038278591829131636133118574243522555,15603934671473906406200509593173519540718861447926536905463814642027201564315038427135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4728689454222995585905069879881866052656984332187536813894569894852340579767492808813635017507824813800866399043708506587964405710864735430076717367322348986141795304167205909474276422170856054498171058375451450640631657416376615140078118212024230821116215728189183344231667943144172855673617752595507483592452959455523557728481225651920278390480105495543337397650702176065719635159897085000744735670800738663275569279507432526280479529504525636383599440980130508942998074907901714586647054694389938482234958216849545374660224666701968271646497393084073089328033550998921071210484184739386196806190398626415255663782989887881231195667296235251820261214460379369004404656075459483208980040902915660102434170189326296221917108991403412729018352542782403486365639777249557113607381289443529298986050617399086591813010115201545406065331245526432266773495347619412593420034550419920200923701952880246366499366783621649263135141774242368473605259011531255230917273431556806465237650495179981545120597761920633115855496296490622805561870471873016086395376695094773717998876111992801712827998293570447941540600369827288478357377667246597346460329892463071731848893368317421231074525483456451333961168085096520532920676430809367284893790765361975214128269142338958969746859138978345652259019683769025090236345969929194278973130843079507907842476150045216436615958603844396936665617646191262559438126169388651432642328619858043851414014043443373999097814946527851143237252074218018876967947046233985015879369887729550980774852594619944421913959122263839473533762525116116647997904454008365135300594830098304619833704277558924638084522077310458301152293007829180382559746531196646050553878604910213278643094685038379527460526493571751410359314605724242207228578030747000794748339884272325005672023691838897645125111829950747588380345179441457779375764419274318476454760722814950655346823597255341524432670165572044693662502304022692445483774565036964237939438637714866158347915629590158987755764403058604922034518363627338601834556808502399905092099950775184224218881544657780286313654530176652566363058694348238447878822655328828753945239535485106435266038499450980134300359688960382233466706895933683404930171007891990150471699594634780994631068001925352660444768669345905464463838948829611045021326003614069010313398566648497964805896324664333214136514651654120457939026146990892043791160196003755979445056404635030552828152852838765991960963483109157906655002111008636836500286825074146290936922153932947461027867039691830518790459745248786525983423797715268212716541852161687048827272485664691406565520992567443937172780256384279731461513124308939076885301561312987863991380855389821838102988227401185249971349870130810709587879058259406687591263683639349101839654740721331015466013969565723842565876241710682304729168371718072875156651277904573805340048469103759649017952111908012469493582748327376443459908030361575951451612782978398413313348598806901226552941838158912661261676642305499094382)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28383000808003759968442144343284619753472724827813447182802751117214066758,7870416797987819178001300456384585,25962603507745050016952017342146676,51628377710592321761291071264769377491930083151899256182712461,308312833212951669333338254,290413231791265025095642552986442804084946617119115294709617769360867323586716,3783299521305122719464814520478,305895129976414305964140703,51628524925955447460551420247902868545270295065935662512777378,232136781154625934971644067,1904776274189510116464673306236747057790463284029098939345877632711582961594968231,51628990873446097569692539501761001811611701228050992663537834,310730390442896875689912493,422945697718667662159697927780087687630765564188371282953812486320,19064343255906102722836430788862339218266431317230829860968405995794637502673930299596,23041778044314926414897535674624207,3050435381382128947448821459152,51628623005671524557481647673275794982176509129446030243702993,3169280050826692269940902635733,29856974723799011426673701659519191,422945496459108248794452601092862482783636137613342017734537816305,232515420433442826970466817858836700729683142479497124007544668207800907114776,422939670205172299868496439467437614798489248333739842988363491613,51628377710592321761291069270927443212706207053962132130113823,1904750941136214439210828156559946838795436371939952234794794422850032961186834720,2971186667128732985179490134310,51629088884306447224176098633236043669920274616605690873784621,3109815400085126236027799709998,3464721778320771480522722698078626925167736341771815561628810874366256,3644650234838872595242509936946,18214425615557346254309166204627049700631292088886491632082564185351786743226891315508,422944692818446618722112270523696138930084890763819861038496917816,149212574642645780515300689548304791147571544792158148090975903980104898180198952459741498,3464721778320771480526011879894387468318501556590069527042999950158143,2297839181092961379203284511041,1307904922478602649604617967692906731845052790001478932703770045819698956710599245790320208205,4209129131350365186308995197264,1904773562742372600634897133541021131004338098228754118885703259196052104120019284,2773112635984218767575747275094,6302304173621452292258056910201920644431886726424683784535,308310325320554326405720408,442485446296811936375318873,232516304045719527008376365061504135853049819170560818245095738556622067640667,422944692818431650386781472781293137821547856954751911144849844572,304672625551501635699550558,51628990831541923248561756589882398250970546122630216958781792,37192094951266923751778,1904778086202250097731396016190233774717057029177736117542882277709326026368526696,297423793991242603572078953,28383000844207672591828355614587409384199744276427744448342861233618594154,28383162633512583462580806353935295420663851956972501371104701409740106093,422939670720108761628305321323803865153210421085649228702336592239,85080734004695224972547160525899835762,1399409924938080167488070440100663796705652,3050424504739119251528302045558,2832481768008691151386056272248,6302292201000039277507998180636544704715994366374820882810,28383000808003759968442144342660111772967126749657145907599155281902872955,11151712112846476792593413095096084874974013820,15603719709787868686015104258906955279546088091333881891138719439133440511741067569555,37635519740046482909588,631625222361430574600788342190643834661269,51628598500710840167999260147118861622207749228393538564565399,3464730012271972328607159404898906499135782086975647319993986523244961,301058541308287835116972450,249917580774117165003100735619352635811,118395950399195983826317429840086650120174567565737,422945697399923567128640037619898887981326733705108251099153213866,232516303830007037151340774515690792378506623872799792497269827306586478389676,1383061744543870982590090317456573585729967,310731423965038532850395568,28383297420079471565410234375430073951375826321816137493553860210144487859,3238215746739728341439491656403953935741285027548186606686836109374273543507928738724717877375557660565478732181802199551]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 9883370334122904296079743752059334521607919671785257786652264303031920921666784817216199460259509762576773770440557502455442662297603416934309031057667517805756576793998259717674046770589778313996188783911553356390933505764386939920215663371503051974507521687814847822096604849689666829850779087859132509516715187030267493965280119078135499278001452820759484478802465157538159525989011968482979757305898830913184845674185210260936085978254162202885955854701868535528657813283625024822960831963017631735812197749802968642950173713199974741530423504773121093545411467030099261719048718678036116445295128653971641194567491222204412462515236864630551550643123584236799270483567597437486641066348507307338800966351787998930783001332904976924218105414850797231626478017034188419612346077927128143049422590387059237770328225239926406022119122490947476404129783566345765201525300997377739479625010392432518685619154517379788659766870077272395358218686993747690291901888123975182307897997541589153241691279279994179967918375957461956292914505700317186466884607465717274580285682222873302476105428236452454983251351093421231661010784266557125749815121270688068271444594880360249988838417652905697613363950027202086112441496091341108798113224431919792472337194126019425250871889475034003120754644718688009493699097994410262451325747286912485015804931983621419350005260114685145652696364832241037057792846019601589249268604302981731669940996301785212401890628022371400913367367153582750392378893047825162837915714692043425741193632270679731327878750932815967381836707826747026653215598521114920197215181599715516752582942640413079110284128966300516831080912603846042962075926840953092719535413043426526204670631329233081523234035172076326458027070546202307920842580759030798408118336505576305371402227347287579214388069954474384937170157234244492649185275546132696275680288449293233194172526501832480964524110407196269204361094539966765421233547646657123935186081013091869479145201267352720796073581014046754892531671361032132200308999004688531787064131100698518513471094528091547740591158792849031997575521190116841798319099906989785060215861944886825529583816982891371615354511993504749086731094366413296327050012767288048331921683250361659577383302850624466434461971147198120345723760648139367738505121769803580605845135233952822391417010291675764225449571662513357096395163762025784713808475480425173445395030495232668801749041449249420301277904673014569094526200097207244571704154225889621201146545287220397112904135927018223277950350758454569118433260806159596207371434683596432038294048749399889910146778430092315026220276877197817421205726099097994452022779346305801088080067675172268448217098278335467674129931463116405040276888735680477952546015299324854930357571918627821791300604950532709939824263525981206985021527854198200207773039123660847898214595845609209291225182552516791266150170028767794343652255211908633532376580774213629241611828072825674588202288083368680860862063263804643081848586942053251766940610335097725300979512583149566140769672767153147045973511164827164761)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422945697007493948034235042748729103018723102175359171402910149316,85080734083962072817891212690069269190,307090181988676964978174663,2297896008576269410524477958857,51628377710592321761291067276760653683105171046286808285194954,51628377710592321761291067276760544725033292900686155393805003,4449958886924626637,28383405301005964425528955250003622237189136170127676241245114582135384787,28383270468361733860724302345857258643621200233151105029935228595778005807,232515751771189012761017828119411665097340332128061196094450410066455519734576,308312834077754950122187570,232516303830015269494941525296224602361453456390714088523680474799378743601972,28383000821169001802235381374225344248409949754528542998251937003937901367,28383418780979699857992485309236955940959972194819072373464761464476052282,1904778990828028135870223528849313384873936800034365286606426635698502415905368895,232516303870446957152066734207691315009036069883255509131080686028241893763953,2287990063768978781201242532755,51628377710592321761291068606313177925199784959919223779306388,310731423892980938812468117,310731423965038532850396054,37192905966452840246167,51629113449147777412020429736682969969035354625027183088151448,310731128745075759459642265,232139881090439204602031002,51629113449148873538248427913871622732659891837291925037558683,1263255766827695813455123735332400299158428,20528215253519584936564141585771421,1399409924938080157815483147394946203954078,232516856225842506077975586152678019366256946665806096135967723462959664901023,12489854733686632744863739597915809468383669154,232516193321165900839095228889056251852777125740551393735532287336586039667622,51629137999004331044685727977345613308653801820956559718919153,232516966397638226888248662173582904156532880312534733008418425704432874728435,8578361952818933694426678916743109726976271708913730321280814627948719624249687891389830730099710,51628966284663177953067429965473485388545792598513211218373631]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 51310955725761699999742914790007957630414921352738308765501141770423150643157528300273170694272506132217558040867985103977778363839008749001169780309238142552565824941384038447382606508983139655268029907391541311663909702588271950352612956732060782616762522003411270279802320505942928664627295036296870414234258262354348992449747159788230789469769099236311226456681396012145728178450925753300282527103290876018109793207284469605013066340152356539846226524018369734283224464358850592572475940670622857456199450967344585342321135127125941612405473043511935732275993970001101259635358235297011135174798018733926415410373829432923871670191442374888450458703746016682268993796811705292680689645802305193105541653537411093422916727847665782018131982793053904926942991373963397541102100885857877256150237156316990565803171841402030167982110089999627077988835277395436242555733063381530541458263905912300633697635228100711739297307915407251434773299134842784211692631603932865783775207013412262236864432627564108094269646706966302745248626416707441191684768819195301859998125014554712325366043099667769411617684439363248418111345949320921308480224306876257211504195670437838388652023868361022998136178393547646013176508504196500266761437984731158469017607280964006732301694669470521569672329505713902717092378724490325257871467518333453399205666569314651627832026799113630186313073642646699999321812121568106108594550315349017043880132496957291882074462240413707946624522320328018418317060716449155608039203217688657195028391188597840653587967701359700352881252566295159410072880196176833700638509492994647202369644419199846743802946633287415818198012086563059303858936549914905941202345010853663098362465446058449978679663422489764134541597630513497562267293067245184609233552014528033523533580140690974481779818057996043764689834374250175579190809108278475795330853560338204433131771876184633612721986784135765589785277818982501923373052803992974729757492471093037580945168185677442478807365274396409606750758362180078790435627874743399467362070316547898777461551930129271786796816071876948313522573897711157647175786480352276228174589969623808080485608831199937377116336559785406706858069873219504272351186976017237252937693971165107004145169646089272040591217393505635017901166477520310841657991007301000629246729128017347743892765583625505276521465853482006659795365377267125496796175947937002379275683161149504454956555948152643031290455874244586319195793788897656785070434710510434116962934520027460968347726453443231744415938738365844419016148275440237279012748508214982556770147132305910677798650892868349390659733937684357795604499309863720992628603748281136532660592091248547919728582145305063792497536683333278652538442450759375363137872127277867950658820070575406105568392345691291595734081478325402095136257738848177339358216672059978831123578184900247917175877741162854289043299550698590680080641964814426724670569471673808)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28336793219106019388494,6302385000508270865798286877512736939592190868348848221267,422941478942358100741605788089908517851162917794377592175838276692,2003710194002016743724296324674700803746902,28383405301006165292721629168983400815625834543751375360959668853721705560,213351479175073726508293563716667059291,28383337892911974629516112290670870024192692325530212921762783249227492452,36750094003724708785253,3464757985848931864621834438856269757369403700179494452138207765507174,10385851542738455350479259406707817,232516303816527062210778370502059300898577880191248353099929737743346731232362,51629064364377793369954364899845908155883807212340110718610540,696965421338087839006106409514704732925048,549939509884731430982042440486895825726587,3050435385071369669202605419645,28383297420076056822078157373303058419728078569448022373545601886366116990,6302382007352917612109110396336452707927129047526180039854,9168718792378057743943612610030767,1350368050487370535503689223354238159727792,1307904922478602649604617967692909745148181806945922760838921852579086641252710418836326493395,1556451662658871212359211014820118268002448547575136531067561523311836790197185566752322497755,35450833958894656383745428831352881350711791698401585347241467153660947725,287144239879220356423263423633149570323,51628966284663177953067429965473554732535528168225129354407402,5890280121510672350399201544047198917462756424538380915004075935106471402003952575347409965969549251693391350,35121866836939596171138423029641109777495109687909902363640314694302022326971099918981046956563194950123175843961216836972028,1164456191555759222799690369182237441510739252609166847]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 97280652853612347991875984076810824709655736097242706631383947908731764576796542431657218572156126734914632053781685955103111120451039964051532860677170161171670058265480528119020057077794805240371833617547576818221977504774830575853292093549490956682934997408868237980880992690711950754027310001801090658157322846975943515099177406177142985574169391887981067620175557405624602863941068060649749240784679109985079786622918750775868161103256022306124503604783387362816549876281637026923797745679824911698816027001122934552480591667029820803720335041130590772003587612945996260988156581319089385448184063415566965179178924169220896300611870457434668929295989917266792322715874968570735422581110814781179335417636018518280896898641447669412194118071384131810141853915816962421498385888988523716230137522783145012232447114892010791419407895549416461561192411978757239438788571741079960672889802770131401268592424975602333440703442302103859838376664756275779308709634665207381771485619893406166722098462500606070617182126822921100329764424457863301070353231678087383984401304707370724514844365051956742160023845350429174802772798803585704947490864420678114907968630629446001126928580763622963344035137243823404393496464609804537651035106807725618496105949954442751444425786855159006564822676415419603569168122782455100582340595486957993671202948640631675410751819016440258229399183532746416078935866036444626389027657740125835283489157419397335473100652631495996403845973574935187160957998293454185297927626917633462778815010180106784533411289004590103682007777772981490923598213697888041874745091283037495395402906001597305300173498762073392493869226527144668508703914701489080785484768211548280019083932112295566982680523332565868273795532300009872607059062873285086996746154732932481330506508516965497001853647099797022542416264231436720016394668394043374533062971160915376070806562558780053953224544480296980811569240115152036076210961571621796538743431720605797343059186231674382248029003572809844759119936718417902643009042323353427933436204523737688082864822056395335347670182877936930565146518741538800637068348491655170179624048012970236269142897358159733238690630369418858451379383761797898809304568838105075214424550698277450055619387054218697207406609433726539931417631050125534603015363449923476834373536764182448880832822406137287428873817996401330614100057557234350977637032727846557503636535130342239955584331148635230329911814192454354244622682094695336902466976647716901361156491935424088745210869861624673966295425635322325214343235929677076500391945813006844722057261056235217888750244695653786150044509482195048887580955488863835136189985002080792871670606644459641665074963692743493885077445997879588215842181478769146827005237506614127452397482035963745508036233069905405648577941429745255918549098453935571694908837719311467053443102998316676597674263710077)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [232514205685637643504234121561444650471376067654855330972257305960641556033131,3464771154907979161709183248166919044470522599562368349750189245247108,28383337868228401148776656555382532039240188818915839505674180220717281035,769322778442387607116864133977835332331850790354726901,1904777181245228666632672168424173538024035466286564741269325501513386556476796922,42186938441093329167946304538368813880114890442412155267132372297656020989,28383337874810419378049507371838526334022406422295967340935412285871403007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 17014472143662162943136508514947192169306488482823362084959649823933036137389354251074880485105393072383027211842493050707420442630996222632056406252348008362694153677241291311741051409176479415717127680256870178336310824287310381044203779322809707950971829701334253388192770318390369101168645394980212318110511861193463317916406747870408478686223076583579510351850308936727472778633595163980084380421789930318738236013667209726227349535291250838579260339821968527667809982519095858833480579752470395337797942056661732210867441308272521153535851718840455219479709099350530408068771784080969280168591635521554384706304764505398596970333704297812104628402070540487366428820109174580600042403838615255062765730133056948592281388605669021311061397898340936168460400790342023197853768132734277347666511944945035093928171267070039102963403789534183904279719536211633341391070275369543346240670336503363892349698729270080840898702218673118149990393110067651570916554418906792525779875986260711137013945884518247099180499468901629967551831744887909689653995071469571137305213081449629540395738909768431475974762163623443553591400899031811045543181702249609251454072481392932326935510359487652418415572838907431299869873478252589817408594333504710907939778894734013577508373483940418097514733453577218741085919329454170971789364290043862744653373396863975638028715901090999744451900911626640435789295290722076815534939101617231400039580083301852657291611718121536312866880691134814267423426581447078270700818704693977600651016479974048786059734703516550156669464665706972160042459051865109693909174068753372660861650676709585655804003190113182735737637269486933820679801778976808290672259850079054360156665157514234464754964000498581154737793247477666710333079741930992642367520155507473104827186685311813096279676425212235578124168230925877260481280723405361561022317154388176501635380459861539141610595580250929398986871054088777262099874713647722377019616833493466683823684738731601223504083454018634586603703485830549069850128048537421455886868481946912909806722696918754751247705056395462372546431990244228892484805874150056174904227686859548152955125226928706024764489369705455913605089355476891308948243625487452685436153153786633610890931998422672159550710978293380780736189465219036395175698274873595114581962508314562671517336545679852333026022794234421722622395758572597723695337429510251619768497105344006826008472175004309589834261930086150812321252512652592704927637448770055974921538983306347504253672544746078613270622227860161209053878683374143557887737912899091057295977952687239994449155568721900494104233096955886436077294672905356884776902375719199009689322676110242045907874423390800342599993766644374819534599105048998288221090244026747103242474551584997062141840329261)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [769322778442387607116864133977835332223751203010294271]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 94345852514642509988054445329999539360813623296178986244337181052673091976418009304895692612440482024540616384277645589449308909303611028643481077525751100017142800907417852050157696706648372406393565625246079548256279113141559640959653822433144545394135761492539340557248468013630103162264108363703988882588191713512021314048343707716246631279141409085700271753146679149020315534198381549400863943043232663077031252273794825693379319919136322552030441441150937696124390216791566298080207476025786785255519321017600443498714553482790251411433153207833381280071403399257993899235732302039766731321827501584618771587939039392947464404083072676863101306218203996526955197189632215635491588178985022226983229854948243414478787158202996323971210688802678461448659258008947227059088078883072728675255371609030940695222547296707704611363003901832200768953486072341988282790031626278703410576578029897230738834694246196413301482244051344388661770547452188425052597037733313790261912715427097126831269238845328394936044879648116126025787341097652146722893239795050447387422162414099915363196871538775025121998987871938326735089793317658205097128092884158383829805792757675504430775369949455226378515740087479513021718955580023082044509980695096432842749839503230889859345882108611507372884232954931782730142402140779862026640210184955545084666168449356545258559471942927716128668676055186349725795495275146958770088150250781586367677941940140963445002938007735570190200423565068450352230110333588711853367413534720278990136877656902983387002728024408206881772204890220432025963193869508649269211450660690309076318822527987326520518180086698914650530150258365291045408670071864791519620025442274876166133736435559214496872387058807071553251372466002548313700633343893125608962106248301849433309971287448319505850662912979567543433253496775199255787106160824452319451420842633559465038076466926223357990463558601698166144538215498220740858614210930709978297335703846555321545966451677718338956240909688468155717475739137391264527123963895423739797455590470069059472704410376330347443692656311576674661995048440941891691878824533978475393680677509083399411734385194825635027625158640793793938229982115503296346730156647346149829964480591303052483070131236476994810978878311307025682143442266291299111087627031409518740479596876612609808763307793919089625732937589375833995785792972052608010838925884227697151241208526807425066447867490435313352524934478388514906522891845915266000751881151796487066197535142009889180963257436502489847449970948319244842438851604113369534260554205961161521184049269383334879751352122947996582002589095141397158052973726374301643028578768682606725889937377813495283972996619835903661617272530371876301521461406945546586619902734828904119324701959579183849368518018956681644872900728819752972860306518840834440753599343839358645420212525449640217187276748406153400013010504340710256438648242546994305022227803099260661342749561145339029525672040183460355408922440)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93911471977830518446882828854716227078094629286401]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 2 s17 12800 (Replay.Compact.unpack 2 12800 219886754859838)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520680051974752037720952676351507299226244690150072757780480 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12801
  rw [show get s18 12801 = 231584178501592337520680051974752037720952676351507299226244690150072757780480 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have choices : ∀ i : Nat, (231584178501592337520680051974752037720952676351507299226244690150072757780480 : Nat).testBit i → i=45 ∨ i=53 ∨ i=59 ∨ i=97 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520680051974752037720952676351507299226244690150072757780480 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520680051974752037720952676351507299226244690150072757780480 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520680051974752037720952676351507299226244690150072757780480 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=97 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
