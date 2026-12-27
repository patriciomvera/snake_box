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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20342374440963) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 112709673787525) (.fork (leaf 7527046286980775231620) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44531361882121) (leaf 26940249612301)))) (.fork (.fork (.fork (leaf 44532435656717) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 46731190542357))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136283269))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 47830433718291))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (.fork (leaf 31338296188949) (leaf 48930482233365)) (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 48932092846089)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (.fork (leaf 50031738724379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 8043618172539944263818))))) (.fork (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 18143888236557)) (.fork (leaf 15944730714125) (leaf 51129237069837))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)))) (.fork (.fork (.fork (leaf 1302559) (leaf 34636831121435)) (.fork (leaf 52229017165851) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 88521357582479))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681)))) (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 53328528777241))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87045020344130017658339344) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 98417767637123)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29140078338083)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 95119098552453) (leaf 99517145063557)))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 1384489) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (.fork (leaf 97318121824393) (leaf 128104984289447)) (.fork (leaf 128105521160359) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 8633913991695816810634)))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 26941055131685) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 59926403915789) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 1433647))) (.fork (.fork (leaf 61027123585039) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 97318524477583)))) (.fork (.fork (.fork (leaf 131403519221927) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 26941189365777) (leaf 62125695688749)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688721) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 106114751783081))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 31339638579221) (leaf 29140480991253)))) (.fork (.fork (.fork (leaf 31339638464533) (leaf 33538661720085)) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 93696104703966975552176150)))) (.fork (.fork (.fork (leaf 101717107859607) (leaf 100617327796375)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 66524279119897)) (.fork (leaf 94300641436780481776779288) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 106115288703145) (leaf 101716973658265)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 34638576050203)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 1548349)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 33538661785629))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 139101174472885))) (.fork (.fork (leaf 139101174472877) (leaf 9298010295745849426076)) (.fork (leaf 1564735) (leaf 69823350956091)))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 96114251527134608588390430)) (.fork (leaf 106115691372719) (leaf 106115691372703))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 1581121) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 106115691421857) (leaf 141300197744829)) (.fork (leaf 106115691323553) (leaf 141300197744817))) (.fork (.fork (leaf 141300197744801) (leaf 141300197728441)) (.fork (leaf 106115557105825) (leaf 141300197728433))))) (.fork (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (leaf 1613893))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 4899528711) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6107537483) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163)))) (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 44535388921869))))) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 51132458688525)) (.fork (leaf 59928551710733) (leaf 114912724082885))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62127843385361)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912724066449)) (.fork (leaf 8855446076609906966728) (leaf 8855446076609906966672))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))))) (.fork (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605092909203) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 51133264076821)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530437)) (.fork (leaf 121510330785989) (leaf 9003002018649834406084))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 52232775721031))) (.fork (.fork (leaf 65426915254343) (leaf 65426780905495)) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 51133398278219))) (.fork (.fork (leaf 51133398212635) (leaf 52232909905995)) (.fork (leaf 52232909840411) (leaf 50033349713947)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 139103053766869) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 140202699612319) (leaf 140202699579551))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 63229100056611) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 1876069)) (.fork (leaf 57731139264581) (leaf 59930430971941))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134706081079461))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 61029808365639) (leaf 56631493189671)) (.fork (leaf 65428391780423) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 136904835916005)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 132506789159081))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 138004750229707)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 139104127590605) (leaf 9298240007368016167084)))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762365821102) (leaf 1974385)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))) (.fork (.fork (leaf 141303419314385) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 113039213253971785714155574) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))))) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956185305) (leaf 9187586568371679461560))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (leaf 141304224768221))))) (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 141304224719037)) (.fork (leaf 141304224653533) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358887647)) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926620958785)) (.fork (leaf 141304359002305) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817))))) (.fork (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3227925))) (.fork (.fork (leaf 3277077) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))))) (.fork (.fork (.fork (.fork (leaf 3162395) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3375389))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3178785))) (.fork (.fork (leaf 3211553) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3522863) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3424567))) (.fork (.fork (leaf 3309881) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))))) (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3211583))) (.fork (.fork (leaf 3244351) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3277139) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3342691)) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3457387) (leaf 3211631))) (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3424627) (leaf 3252619))) (.fork (.fork (leaf 3277175) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 1138767) (leaf 1695883)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 85771570872336) (leaf 86871082516496))) (.fork (.fork (leaf 95667175669776) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 125353990062096)))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 85772107743256))) (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 10201194520) (leaf 13892780056))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 125354526933016)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 95667980976156) (leaf 10469629980)))) (.fork (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 125354795368476) (leaf 136349911810076))) (.fork (.fork (leaf 138548935098396) (leaf 139648446742556)) (.fork (leaf 95668115193886) (leaf 10603847710))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 125354929586206) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 125356003328046)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15301640271))))) (.fork (.fork (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 3, 27] (by decide)),⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.upC 11 0 [3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [30, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [17, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [34, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩⟩,⟨⟨(m.bitC 15 1 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 30 1 (by decide))⟩⟩,⟨⟨(m.bitC 30 2 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 48 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 58 3 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,43759800330,151735020720140,46182978195469,81369497767950,310099059052559,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,59379265671195,332092513292316,340888606314525,464033908625438,464034445496351,94567933251616,367281180872737,376077273894946,393671070552099,19596021796,27651706917,23354118182,27649085479,55572729897,57720213546,62015180843,53959954476,57720410157,62015377454,62015639599,57718050864,62013018161,178140481753139,230917039886388,230921334984757,230917037920310,459649822396471,477242008440888,512426380529721,442056560644154,477244156055611,512428528144444,512430675628093,477242006474814,512426378563647,28725579841,398961164933269543421546563,55572860996,58794086469,63089053766,55033827399,58794152008,63089119305,63089512522,63086891083,34536232497912903700557,178141555494990,178141553659983,169343313154128,204529832726609,239714204815442,459650896138323,521224621297748,459650894303317,486039175204950,521223547293783,450852653797464,521227842523225,486039173369946,521223545458779,21745864797,25503961183,29798928481,21206896739,56109797477,59867893863,64162861161,55570829419,408630210234900743977504876,208931102888045,261707661021294,261707122053231,490440443531376,477245765030001,472846644777074,490439904563315,543216462696564,204533593116789,204533591281782,208931639627895,208931637792888,200133397287033,490441517404282,490440978436219,427975384820241810414702716,244119770468477,244119233466494,226525971714175,261713567125632,244119231500417,512434434576514,525629111111811,543221297156228,512434432610437,525628574109830,543222907768967,525628572143752,525630184984713,521231601340554,552018464051339,521231599505548,552019000922253,525629646016654,31947657359,33021399184,31410196625,31409672338,31408623763,33021464724,31947067541,31946543254,31945494679,33020809368,33020285081,33019236506,26577834139,26576785564,22281818269,3664450022650534889795930886302,66311590047,67385331872,65774129313,65773605026,65772556451,67385397412,66311000229,66310475942,66309427367,67384742056,67384217769,67383169194,60941766827,60940718252,56645750957,302267762492004626020765870,274910391472303,266113224183984,266113223659697,266113222611122,274909317206195,274909316681908,274909315633333,257312835670198,257312834621623,257308539654328,547622564827321,547622564303034,547622563254459,556418657849532,556418657325245,556418656276670,538822176313535,538822175264960,538817880297665,279308438048962,266113761120451,266113760596164,279307900653765,279307900129478,261711418069191,261707123101896,560817778692297,547623101239499,547623100190924,560817239724239,543220758712528,543216463745233,279309511921874,274910928015571,274910927491284,274910926442709,279308972953814,560818852565207,556420268658904,556420268134617,560818315170010,560818314645723,379611858025047785011482845,3723878398533908715133967536351,275657520292919820109484256,33946116849130403926243,295012731564574974149791973,394127675786517427570020584,295005647204103767823323380,3367337155829698736959615799541,251482546378130106297258231,311907879299243541086212345,23909610725211147211002,2416152828,4026765566,6174249215,10469216512,36780085506,38390698244,40538181894,44833149192,3490025738,7248122124,11543089422,37853958416,38390829330,41612054804,45907022102,129756600832279,116561923903768,116561923379481,129757137703194,402469848453403,398071264547100,398071264022813,402469311058206,402469310533919,391704363136410020340699424,391706724319651455163306273,31289353326164871090466,33650536567599693697315,394124871286943072905269540,33945864629959086248229,191337842970918,200133935993127,186939257491752,472847183614249,481643276636458,468448598135083,472846644646188,226526510551341,235322603573550,222127925072175,235322064605488,508035851194673,516831944216882,503637265715507,4110115690790911347499443425589,101210296631,110874169656,37635807919851809476922,257527913381994995692802364,19797899952565706490440786109403455,111947714880,110337102145,111947911490,102821105987,110876397892,295012141304800008190693701,114094936390,29856974723800339790458176694391111,25475964284228668315065503156441418,473913975381508598435877195,494455678061052546466845005,2297839181240535331792960917838,24339961177119318538449310005236048,22068380863841420033864592079065425,295012731600610359648588115,2139382855178826834701491671380,113021456725,82956423510,116241895767,1911609144309427916660282003801,1911606725867474862646328332638,116243075426,301056917940763964056211812,3050464403865959057973161628005,24989077512599129068293972283920742,2416744296976998214624686018920,110339068265,2060145021258005580073207730538,2060165574030118826483497963883,251485055297462513474867564,85080409585215455019622469322819801459,5709682305685905030576451060872606052309700980,36750364204313750999414,461828554846805749273661816,85080409585223917500413821525277938041,278084965896596592349352315,3268312835528038054057002471807,110339330432,102823137665,110339461506,102286266755,113023684996,102284235141,2436495720376259463441191375238,297423793991242605182685575,249915471680825423594669840455506465161,28042366043830084112779,229723062631056051436032396,229722914912994870753530254,30550979072081988686225,30551231273664879989140,113021522325,83086161844304760700203810415336296856,478750269027835068952154521,484784271504135513069195678,1535532158532876009524369463934031325434287,23446762641284667271572897463931318,21012873488846466820699227309609405,102285480383,696981374102783342633197795423551758406081,3819501137640591811,16271771549245702009440860884557930235108656515876122198384923363264434488342084719060,2416141284775542601748004024247325211182718803039266190783209261165349146003116514,1807971555185790424687225544559396967032240427317926667396201314142169987902156626950384148914261287634269781426441998714604101964287]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 32284534462420313953330209424990321023025197043011879068910536169944152046632064078647023781292087812511530296872589619283979297489633516536863898121577419394848761433334134826030818708700230234613172898675623811496041188287268481945606339701265477998614535859441186932484233467694988538619271027953380793225861570305826499264895090023184443599116074360081534544357713832027743597407726777305915879406531678048921328183996591083655302590046676987354384657653532035010366555571070185094656128627758158244228321258877582058155946629481637088838115267118658348410407035526444046068692955523663269724464034067512149718718367956750354322418873231629306243536426031417428351722070312866302560500412407801903713704880231849807049212770236928989567746221436412596381085647565843533984919549470878097769824102283301069656211513773256284546323424902779754028258458941260088980989099507321077626112303644806853844034555431236615610930612206256620719128056950663515144242226242376949595080775772857176696888827611330639257151926023367787217972730769942697263894709604841783433636514680351155625646578675790937844047208143762887834089099471463959493961310133521662020409682246325033146766237692396338857217595006245024202881421695609403068626867254114553210480948659784667428944460703910362702512268633052085353718583998903176263754143376878013067682776566844422399795439882107050360443823119366594415957778552515587125905361644929772247630636991474966881957643933674758740246673384104346045240013272403308300124361585777514589508921407859035181617568044481398438590777198675155500600488308629102633186755251356689316370955299005731454999513972990892574295656694636769653253377097653880385043344882548367528642134295403882157821235972936326653436481809570066409969402146270204153987964539879309475930147265288115685572583468482696073530988233049426755123445216365518208564064277357552621093745098857574111033258338457331998717678924041164790047647158302030213402926750566934449665422806041954495262595473873821686058090051380188468703160190439519151630326893065772397147215636912055580937653239924104962804537802690042079356452484856060847527248389230527083224307627140988100754129747951874237575248225461866354096889334450880333273885374618609277721989996477819369479734782054551349052251462918037856121606409919738241699773079818636522883684080074055585975978766974824503206263163023719342444906645910814432492758368488221395806945163154626348644194216517973359001001289143558963427974052517044816385301856889959735162374894822049122156760022812166040681878743696162482212260985421138723914468047173595370855664650503164708966517917559973541622304742132686447303697492654686656384259644326431206783990332349297737067442391096957613260685706135174372035503979199768057438286319467932854119794228000456463102197045893859387822417578166516480339647154977074804424668664638893111311426401301361934415225141605466656601819081581866373591357690679749886978962138790509151265623423751799065338656985167883122021273642494465182871907009220748025519038733837932060843173711832910871241649060673005702293761645543692910642137943948681753917335554411347094649108506190230053162873553662788235361129756405410378254894526284977853926710873386233137527603012646301012241551901936249012201336899890909820597621870897883563561861353796640588070922303132767447828793767403020689419596514521434566431535080000391960494152873856382641810808782424654681204056027599850408335338414667632233121115176840013185211655439910433950003711450481681365550938347278654882529087870739687922694724868483149510893305124949479198041100455262558171576535302571696099399451325871502526879089387426148852250463469772121727616702837390566722605488325053015665465881373290728677952562980340078941507223733367385776037304776998391964118216738985043682861783100688380274737036139201519287532747057474287138392302618791972814560005676405886442746310690353762563615312842469822377793234318404420079723796683031797107395604223997771551705767778766138444828669049062224305314495352660161305581178574887441374994283895115422579223442340840706031682659407892389395646568895714826230199515825365273421007527346178)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [422939670229692223406514860680807331981306579979517322537713701439,3773396000105323967912179667520,295004909280271238586569283,22473206980309387091223429402202698,301050571450086497807700565,308304126367774272855937622,2525627403204806843238224007767,113022505560,102285087321,27747218134252147839579,3783299521305122794240196153948,233347625940132953938498145,308303240906006947791934052,105505985126,1938474340153056681989179226570437772317288,470277161668759962972721771,67797605706495997883648211980384342639,301058836672367999631790704,301055294375075096216507007,84567036545,3119739471842978618173023195778,664302963572076130396118206641637491348099,2139382857244862184151906390660,102283776645,28485214002356463538826,1881890119114936044387171766927,233350725533615477018628753,27009186215327559357074,105505788563,3723877189608053071708579173013,461828407236833154376340120,3763492480381354750471275680411,10304702164991478401066422056653468,111948763805,301056475002715806500065951,2198841456864400492345567285920,10304702166201142054406405964436132,3050424501049752422387882791620,102286004936,3773395998924588214412358718153,111950074580,4129922732009881355041239864021,102284038870,3773381483992414502928971338455,3723877189608053071707773866886,25475964356764217491936660864537546,3525797111177821447951515522010,3464721778521638736055096482521372184600912025849438655822695774983131,4169529558678970041954773570525,114095002590,102820713440,295012731672674566863459298,3723878399419406515654096589795,101211345892,2525695103050705262467712062438,297430878405763610013012967,3050428136091370625695795516392,3773381483992360453135567819753,2357267557714277038278685791212,11374735857837937021520115128706410372061664243,24339961177118580650671964993721332,2436495720376259463441191572469,7545353512021757659198252455695353,308303240906033336071001082,1822452069906183584195434550267,14848397718257734737791944377537533,618778011386913087519835708983509526235902934599026715837889385471]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 223437806861691947949596502076361723357216740937713411803982877912939542398818295541899610903839437135202778442296970900361080668919785738192152331115123554505334066674742500683287361095784722024860942229899448052953681129043745157180769280618136620430586619533719910751071580191235714653448583888505823935986932932143232711029081853974466148983610427514278667699470294451936340165875579928647133884075558529135099340669103938588126531214297260337857582945893111788354720334870924855780911799395644807551674174987848692021456461736784368591372035931305518461529937053702505712687484695871547268805904745817646663828611617616100308327720524391513994998129926776067220541614840255916355204196111448810715479599409031214009716302223067488607710288328413441660956442141267087818916314327395837143611457490101059783412602177942154120145149235151584439947806123025234441743488899133429599331023483485458524338303158291735865390754591613404044222089284148054217619843871926098333949914828144977443620027200647938361772345149607048651780874046437505922759119966878755761965851325427125276800088986313267895219669482921604399431547307501250869861611866064506330351375981562504049099163161018610196347075641789344176279773513627499219813476519248634024186716340710071578256159783545441809333180451853445835572236981149133347274861162963216386405417181091412854041930341695200137016309380265063712911784573481699092402295943862963595307141943253070089663808159163747499148534013102228489504836826199687522088534694814958441269756752583436921350697749381138180489767822709870610627771529089712786923665499737032814675765450353494155292812331078091366143979808146698530438260708413726378285457201939680625187997275471715363927000312337468746337344413345997397341506926774946152346313395700060776224088015974325653662326185254700597372586893828654970466379009047547322648959163721603455171642749659266997253085314255265011403014043578587450794518024521630109114110031398803621675632622799186643274537518480156754242301373923178037140771608561674598410218456320244968485910138462288797043109434603404174194831847413097356845566387315982935928258232215903575304771368570061856989066524452547258734682160786257986928722728395256859829647836668369640491573980491513046366648654069990857111064003144728588669807697534637530439142188146087997141656799491342856905503311718692193741217899855559032979962534239710930297952611940563176553441467862983817100083465599514280047599360857683834000291608766419954435945608367408325202493219666514757875774545699329570642635388367723191587091069342381293179531430721772038566687195341068278611143303581496947990836437072710822947586827387573963374597543444718473822607989236352018025146563824631133377360867668518561241157340510551377173174212670785153413533034595683577856848413684114140698123124789072694398883083550661352368348004517863994662939995242337338831427577366908167012298176222080094733910745116884451495638386561432884318802104168665957994449156547240211422681284761002132251237882898031626458550997355144)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [295011697718145550341772365,422939670229692228522350644839034690453516162473308349199567721551,2495908377567178661045159597137,3763492480381408740881655829586,3050406367162458202950262494292,24339961175909654795021939850646615,2060145021258005580073207796824,30830530399284500837764638853993561,3109780340941191454815375234138,28558900509164714133691707377095771,5397395638355251557166957296275062692178433116,301058836456188620449813598,70456386216624323759461067773664433257,250276129730064859008013432,23041728506159402222755218484401288,111946929289,372358007887384040822150283,115170382988,14005995121513817352933712026755225907368989842,2436495720376259463445487064211,461828554846790351815906453,3367340786149004507199608329366,3050356800613450082208637424792,59818018515166774244110451217749120156,37635916008439206876320,30992789678531565930422283925427391,3783298311641415349487571768513,30830520495764186554687255288386803,250273620774712451441104132,116242421004,1938453072505124126963317885601132298507534,12667950414256144000660689291850073084198294809,30506011840789780536677421177148699,93910713757940280361952289680119649092993212126518,479948568225676996370371896,301058541254246842370397499,297423793991242607867565373,400169500385016218778801472,70457359891139638563532955323616924995,115168023876,696982703006230821012279327862065770960197,24339961175909507221069350174233926,30830520495764186410572067213317448,116242683209,3773381483992360453135567295818,25475914766627096899847914417198533,25475964356764217491943257934304710,1938453072505124126963317885607733932201415,93912230284839689090607699756503908860412258850248,30830530399284500837764636974945738,84567102925,308312981777792938081490382,461828407164757958756636115,1257893376615039338133994247640,250276129856216231750964700,75641318815979959333556766653354797089520501560798,1904778085650110381757213407777275477393407121126400643349501584925414964952208887,691536856232048346561039060810368970954239]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 921310194427162135301937719773816537292704832871690275515340120516518629725502706852380002625118627947490617237820082240311615636236991462013979908008984350375132799390497438760688009575143362996092860947695225317910637542243651387317738023893444035883684053079298312901625136383445867115544997869601976767764169880208786225079522778132563203065853763760598482772186757842603740983652615836159361368413867545656340032655586028340266043666000972846176330583323536960993402190328153180239142198406491700704177840368828399878560101047980824359592220911248796345045045511417808733031590270356270875341465818918291189032632951446299148543656340161445092588809289102098720955858072393521351721194040005731021218576102989829227852166389896363788094191150739862964341896362622819723855980259138134077152026043969733319404627385469748228162827201054615758287357512977630315021174228957179983800857696421924147865837507889030936257355934428742826705511125228299792506558391846419401569386521101765357883560154508466957176941146899412527080973153610296933080717952180179923481408364965958756376392950520940540107727423414070513845593932604733845934808601368574348026727957197044124761823653198339317506441250118172643899461467567585056218309261852317532602927705649489777117437921359900239653378390575666744116535487674097567603713601672535075792966435267689537859751992925728542939711812099846052421906515063108732871189295767394778116391429785239982624338549766710640186755757749917842289222146195211870230974041106447118101022750246229855346834841065634240918029239948273942093287618127803612165954606343094806102527411612948803769993210349001529793524282648001142233768762952540852814493512844357091652485109834038119328579069335529978121257234912577974718055036370641064174676407251007428841305382055601024056976984802147177160444814670676642891425667491420591521167850620563117118029925407849114434982222744644480627596751144122732448197886019881625783545798816326434008923958930045095174647672695820733286921460208457167696249744806628527693800905074637813100808790583434270628923955883962493854890711358656835021549864212337855068139692403099272629359155343157959025260639904880885353721083327665654173007190231199184289870649149336314173013830961347221207652478304468039389772640796710352269935994691987235279436573277443026957352202379240638711956873398531000810007352944248215169988597597469104740169584729890624377670321823176658433396398000526099983774609127003337009399884678120118138817342080497741287848927496038082151094799047669699089134537611015103243329553867798535253462624234998747641300193925833387246501988886208132727231275103385273839736291962843145438904873533873461236665544983812539045847347045558064616797900316167396166394405185641756351146495334572499490402027334553757951039449214422028954443625659794958990231937847071255363848636798916113849594122490226046113307985625125690704630802302299229682763132195229815941767066897260422401956249436290512498562461638698808404127723668808837377004867662646717)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3783299521304960605267365434881,114097165826,115168155140,3119720129029576518541408605702,253228318989209752806616308309103351313,4129879201086446822857483097619,1257898213499594034883698890263,227305210955793596409878041,3723877189608053071699988223514,27585315141253940271372237661836828,276871759909884336914339358,3723878398533908688737902827091,116242880084,295006385145928715806053987,3733780710070000138483015849573,3109858930269051490465220040297,24339961175909654831057333939377782,3763492480676610742045980366455,82955507321,99063010938,102283253467,2436495720376259463445486868254,115169990431,3773381488715303467134850045729,3119749143249625618192473397028,379621450313938518376617765,3119739471842978618173022410534,696981374102783336583550534367036677166888,5709671416650001142840271284790201343992960810,28558900509164714133691707108661073,2416744296976998106867177789290,23041728506161468258095874416711531,30506011840789780536692826153064300,85080734083956028483959120700346537838,3060318349957280364977865234287,77103986340849304360926141043612718961,3367345621852282965716307154802,124241644672736649911964044204494490398138194073459,769322779111448076692855910744743339049465461213665140,301050571432061101766023030,3783299521305122734857977960311,3763492480381408725488492255098,3109780340941191465814249510780,3763492480381300654490599135101,111947454334,162184964378319173067663356096038967167,3763492480381408776077034002304,114094020481,113020540802,241814238730091270764697475,461828554846790343225612164,249922448552422044946299815446302037896,1822468994867658184605565196169,4129879201086446822859093710738,2436488466673677744486849550227,372366714822651027402135444,2466199027616526871086307973014,295005647150034184015812503,5397335743342004957008384139956039195459458968,23041728506159402222755220095014809,305893801864919384413312923,34831632655246777522077,25475944477188039748974511996180382,3050424501049698372594478258080,696981373615926283982748220930853237168034,111949289379,2466271563903663596975080740772,2416744296976998214634350712741,3733767407458171298338078070694,285340734711801393967175592,287123632921345234632269049637967239083,680645824944624516937202231289189549873076,301057360662648111433390005,2436545287220325404174139561910,3723878399124258614864468776890,454574999821002989960435644,37192743583977506772927,3783299521304906568672933287872,696981374102783361978372380764608531011522,116241962947,114096773060,2436495720376259463439580764101,23909826915584906827719,297423793991242611088889800,302267467254038449236809674,29856974733472189105270564448540619,33649779844097590302669,36601258895891119216591,23909718829193849739217,696982702356688631741398027796764844824530,34684040540910610683860,288967363785980987213879254,257528946796050265823352795,23041728536384761322409794609125340,16772098722737419833344466591986353492928370653,4540129834176255967,23909772878986988361696,32321614270791040505826,3763492480381300700669818607587,37191554706249824999397,34240472037204135483367,3793203037191682791817545258986,3773395996563116707419159271403,3763492480676610709047746140140,37486702611429177890798,3763492480381246595901639006191,459410703171527897864083441,680637185043761743939122031412482794526706,304684728561435151883966451,252565976928215334293015313978604918773,2416724951802412891149093476342,3464762923568592079968879200433686110763670990771310806562510963382263,422941679662461129174934259229872373740303259732325343983180355576,422945697007586746081143475908242927908537463061957774577870739449,422945697007586747542645113239145846112222295778240794233803282426,3464771153100419091149797223402175936065372255129621751160309428951035,3464771153100419091147603588261863653122126421652846975427362652854268,3464748115835626727114748950127137214985653163688972734935252587681789,422944693235270431290965885088823188087031517700818737609768867838,422945898438803625533672541560392443958983409353064074704395343871]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 21029195702674915537549383108567358736065509238734623513445378992150997086261267729136978517664079225123109074743031790948873126613868591816548246913573911880623444145263512472051496771430597494446822585016720972828460423542794200988035075022449020404342677779632339886323319023784574191544793025078585418669881592610363719455576604070159315771349665936885171499225269464318754965208163953057283485660035020897456521269673021188878022406666286015977374295809737246698900060064590467614892026701373198869758548201113263409998755684341608412764463797980099838649304202332358954329699529986195686211674420710851385656777997598529494767003936823165934597624955048311004253832013678301776131787565389430637676507368284077819118914012063935699770251600204908157765673458862355123815805552097880219836670342254900493125678381003846597858061476213256423949904361478342461784858994829368693397767957832157533523506576572896199163553245834745854225231422557792452765940716114034991940777405877007236568297797058575589347708555720620108690757760552014725620046945315943414811745156260694499151052323233498831086525535028668730845118835505795468701797194033125664397264174570437125312319726155496076438724353542324688626485644222320521554975802218490626256755909374206189506059872842985503160365686354271222762759702282138007105739575655893247291893036313695620232993868230013146301179314960359836424058236022689028098770683616466322758634046151021204150976085684513186255282824541747920201728512880113730688894410654139155125430991971406835870938439641675082984257266628716712711919610649722074670474371195054773482645419854883864976316118895009728634330313152316470030020951708025059471122917820601746951648742031891596037724187057816208281302459651269788288994749324409185583670214635484984293613510775861327932371340253103540429233128133059762641303851097413816255633498644056307124588294794897403632844895728435429462943061585020221104317950853941429205878966060530935315079165279637218194348469439981466325767715706049315670161431568714178066996573862138570134237187189837767814935547271455571569459217192685193714174921697978826979265175657116833967635509462323302927299304577944096639911895316720226156590444838571905097862486402455425951815438132740270827417632475720612974858885919676853267961004929265567408709921873771647068093763285304214731195291709145812000316779706882917901986543975912162140989938804991847104679551810782745676479101796792236535080556936921914920929964210890744218729772479481089100106624944466917891631814898955754070041673308237259022619816200273130423741274706234190455540401214439427634896490730983479749070804823921337670647526484957449573617532897385959802885022563479107499489042089648319158740856579156582668234543198986674194619665472407790562014781971243639197286071700686915499987939785191106706768401828869974861007411945780465474073949701844614349037665175834620520364300924922759571801902055627328559025426398181817581396355993054164669140072788561657475674066022964939178782782380582643815842860817175581496139986167605108951768080055029049318171179804766712999482659925439252461476112129767601465586313464678427658235574166025072687899700239965613078165025957489378520578136878047412711382037729431720094541030521075051926602769879277975163769724643529219577438047268832511897391702)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [422940876193427025596881836161217360369162718420769953014739277824,422942884865967385019773881045252801099890635863057555899444271105,422939670965385880436989703370780690381686043124709986400560650242,3464762924171316467169030493469177677533988630752458120056538112890883,422945697007586747543581782651104205346828605603660973602709608452,422942884865967385019461632498853299293425778410870070704222935045,3464731657776627792386637156795853111056577382657855727404928757831686,422943085953947176261986969512621326555656652874217960243570579465,391706724409732243803740170,3464762923568592079976187020847116264046303947043130057715853192239116,30830530399284500837729461193283597,3763492480381408751883483224078,188758245818256041771140290495912908816,32174472690159777060881,30108185147923100735506,32174472685761461819411,34535655962384952006677,31583672463447323908118,29517529023204852635671,36750039967126250625048,31436639013189729228825,340930363327552033328273434,442485446296811935570008091,324003335781555780356020252,285340291935918021595535389,233350725623694065024931870,372364058473490014717515807,379621450313938522672109600,297422908529495076428683297,308303240906033340366493730,279289906697023172663089187,1257898213499503969488221247524,3763491271455336935668464654373,3723878398533908715125376587814,3763492480381408787059264886823,3723878398533908730530352502824,3109856503562975099229216086057,30911660032861337989466484223645738,35049271596843900279592537636476971,236630168396478300677392952305434892332,696981374102595161235098419262847787505709,454574852247050402700892207,10385831787687244639828752843970614,493256788495342665231177783,493257378863210619048630328,483583611051007752809289785,493257379079431785848838202,3961560468077506571460467693627,4090253029095270880087980480573,4090301396164705704361229621311,4209143638755366494641562392641,115167762498,115168221251,113023031364,475112864947218479671547974,475123491568991181428037704,489619974782594029768022090,422941679662461129174934259229872373740314140064701875645752711244,422941679662461129174934259229872373740297215103227270837306824781,422941679662461129174934259229872373809649662597059702702676023374,422941679662461129174934259229872373740309304361423417129053886543,422941679662461129174934259229872536128347613696121347475844274256,422941679662461129174934259229872373740273034224967176479341516881,422941679662461129174934259229872373740273034225327477645819418706,3464771151894847711125759908033704741884598398841489153050656955078741,3464738239794881570201061451611114485680623724849094916163408581105750,3464767860885733068713675598095339627183588430951906246661671908448343,3464738239794881570201061451611114485680702953011609180501002125318232,30255578934535570724954,34682797512225863112795,51628377713585477114571987683064542678946196117648349330839646,51628377713585477114544757782794512665758840418217008005814369,51628377713585477114571987682902164559873211357750381004626020,2505885652097600298778958633062,3464731657776210893733856808206565943421377505393606816897715072833640,3464721778521638736056923939654231569590113101716459504968645123414124,305893801810869576514279534,422940876193427025596881836161217360478128038245914939047705745522,3464721782338288239655357262063589734776813020417711873917896818595957,454590496815459948310567031,2060145022143449308805405612152,3819512132756707450,2416735833167861145145346496635,15603912434870417850074006688097920107333284017202037173896780557378612242326580795519,1047163324318717497426732377431655179097489534332964432669219190567872135227736222891645507714,2416739461273719756116578146435,34240472021809630517381,20447046011897116604632826269276295,308312981777792936201656456,3763492480381300689674971224201,1904759990927122890073829616729722529504657185999804526678272715054426640204961930,3773396000105323926129932507275,85080734133505068915752721102109677710,37192960029468036307088,167502525477800362327216208234809530515,232514647330000680021370088059052720435714552251473162203092987821339681659029,295011698492852656843921559,20852614922617408839291871359670425,302267467019816075650635931,85080896313483610685307660605618067613,2416739461273719753907621894304,27156778182317086840994,20852813059522141571217234651486371,422939670940791112668346614177377825493394724733477280734403532968,2436525944407211570107343935658,303476393019605481078003883,2416739461273719729718365952172,2436488466673677744489534298287,34978377824552296487088,85080896313483610685307660606423374001,411048357058066173695498419,277154422952952319775224271699651991735,250569863037254002317148130494045100216,373576969906822835255122105,37191446432920582396091,85080409565402373451361176314947868874,77103986340849304360926145442464536779,299834856075427733699991756,279811905220486822755186768686405523662,277153449228916991009379161167478528209,10385851615280202687426567234558164,3763492480381300674281539541207,10385831797359241744817104956594394,422939670965394859903049464438310133821298251967582752450104695003,36601637270827585771741,37191933081186291554527,82955901152,82955770083,27585225980556892053241344731945188,10304672454428764718536550725425381,3783298311641415349478980819174,4209129124560900398920000542951,305890702469599640033040616,95841589481,3060328028448395935792596392170,3793181271361012626553894803691,307098446130145141824723180,19148892559436573398894741836929261,3050424501049698372588841572591,4040787420632753455921579235582,1125473186273193690495435806302118689965776031868655874,2069121502376488532258625379062502541662469,422941478917823202656294540615594775655434342919624873630984739079,2436553755900015493231129434376,2297837972314715717163786213643,45677323562231731524274072920384882694458347559182,28383189580287982099678421063102440709719307970052713627204083148291217681,37045314008291889781011,2297896001934901052658784934164,295010370201160965587343638,696981374102783328121069797064632454519064,75529227005228871135702049142757231277619619600500240580483354,1904769037846931837075074992592424378900092936681261487671752873291512950652573979,232514868253286933991796510038284983333701299672034664421506055192378172938530,37487080986365644445988,28383310919801271020309662441769299566833713648277865014382490933431540006,194660524026999681231362346,1904761801062291294081046012598623201381674547777980450650866972126531622251436334,51628941764737447414347133676449469070922435982495522011650352,34831632655242214119730,2436495720228595419067758450995,232515751771187366653809670519713764598290276931336022199758841834577535080756,277154422952952319775224271699652516153,27009258248725089687867,28383297434891423773026148443432317540011712591329922015439274313715718463,3464731657776554172735010767310836217771834006345132475198487225866560,276876482834883922386098500,696981374102832883206426034821534257518917,696981374102832883207163850541287111137607,303468423089315756156590408,680641837260320210849177688211651086850379,168822178809387606603971444087015479629,696981373615926269470915442552304879704401,10142403264407387126731452154550610,1904761801062291294081046012658488866208494358152803511360675659414504876371515731,295009779833293012843764054,3763492480381156550297638574423,696981374102783355926363648201103472466264,85080734113695610434880810926968805722,85080734133492979066594167933251492192,2416720116099134423836301367649,85080734113695610434880810926969330020,2268172147088005049414071228776,259947093583189105867266410,2476177510334664067738701994347,3050424501049752422387882269037,696981373615817302942164531988236096936303,31288488311733822855537,3109856503120091105275994413426,2693894148418124077380078541173,2270449032992933821782380903406934020233598,2297896001934774965064701188479,2287990063768852693607158782336,301058541308287839143500162,229723062631075845329590659,301050571432054504695732612,36602375944750834129286,305895130084535885419649416,2436487257009826217531498338698,3892234614885201898028365322636,102820190605,85080734143402544010713867017989527954,461828407020607583086942611,3763492480676610735434146158996,3050424501049698372593137064342,4050661917871631396599383660952,3050424501049698372587767830937,422940675326108631844977227812350978229138024645043170573330291105,85080734083981415483268999769270229411,3423140386208717221,37193104124837518547367,188758245887610907264672341348112570794,3763488853161210035830299433388,1904771751724090754641427125531055261924852259420628702478982467273152022334314929,73112570400034631188710815706995169715,17525824341162468728607610947967414,261155133526676654541412792,222466703393909317098969530,3464762924171193846566000553761921895391606966717136929231058276620731,23204334450932379557535878146890173,23203690676168195185877944975694271,34241282748907394603457,696982703330798934589699265315005591984578,32617663014660034664899,67798741600669224645452894423341996485,2227012519653604516969650643044061765900742,2822654423304230979103673424327,3464748115835626736094215009888204744429092775897815607701302131726792,295009779797257610433042890,24989127097901136677734560738089419,301058836456188616423283148,577178715886279451109385750502753301633486,83086161844304760256977487909752543699,85080896432393560500852723380489984468,276872497851704879334332885,631635859755516942799583184777927449516504,3050435381382074904257051630041,36749337333015270103514,422945697007586746081143475908242927888729213507572075550310046171,28558900518836120726619945607928284,305895129976429699126925789,3464721778521638736055096750364467389675246359237668926464161142446559,308303093296051953671117280,422939670229692228522350677534724292848296188118258532603633998305,44214974365894249751705042562472903095274088569316,3050406367162404153156858976742,232516304045719527008376365061869511256928721378691196706330205093396831705576,3050387024349290319090063153642,262368634679266714182949355,229721881895320141384096236,23041778062448813709110373809428973,23041728506159402168703226862934511,238184952586128548187150833,28383405307589790582746148260913252350888974431386114035846947963307203059,479174071467806077403963278084087413873142,31288416254140858669559,29856974740725743968868964479965689,422944692891991435252262511474713667718259175077211743036405881339,28383337879747938170949457108784337582479831614003381350449291302098344447]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 247821642048822321497752110568031627890658227035703111969183360997438392583898372764684587510896476311630490289569797153296602466771140847092884471879428911368866878383489076510977684780453191589405158567447348189291668381551411006246995115255771305315050139142298015227482102737618026268995265356800044185206653704927518883832463412753896023815528753158018812495681599212731015759029325701943190769352515255134374887065798364660051642802673826478386072263988282164256282026900101997161123520750813930860583085101719316148439798429975290805723063439142503610775480407987658675991016025527316186161337567278433949009749500907802043345901947355347358702994945492618396390408372016458767538075382334389353375981499837546673495147837902659842958113405712796917101625262846451050715968456958291999562258363605452933465830787243356187058175996176898437125761209231083036611028621160746729742310044408191053368938092915535923132317009590003917839530144516587018387301113860987897062468095223268658696608329342916298341611826966322344894220257050767138045266147858486572814522326870092019053638660866098364683992865812037958263712513634575263423086600667746255148461672707639958526689381230197462703211630501957356048622346346362526218558928882369368687361352495198079425543070217648920941815595472155917502311517226454048183651831038312289478563630783962801717652337303485611532693744583151206970441308285872808297369715930924368888542360031257133645668960366242879444766411175600803436509654648022903674576244018705880961515826692449889805179569523362092117393747973560521238580617715662330189490067543516947872947699994528538047430404826795540710587727669444623899209363361774821568824448928191045416408511874492254475446349603980061363941971050789791398909061517325394650275800029506595349639959060810565014714918095430205204850828424642641293663350584360254259260435251490241012225944387669525391663906682333332011671999599078440057744905753960786105941298874181302629330807221208725084570938844264707432708117784827347936193307660822240692388013759556759143001342379629384703804568033334367293164817790630074939728674019874121336694491754692787386988231117425596414234943083184664970482217559192948665269947075413529433856563644629065188886077599636603233406152414972433951322066268792300150393042496753352208463412959598424370357759667726213251733796527751275677953216840472292234755628542501713927058667894709164352004228341503841386603350181035071548599617773756264860816479592190465501790550043676078132544433697859806632057738794719444626787400184855204743331771788751602187362254587806828536056205376224576865894618205858277788341236828672074985881564787737651213636340796788624882558172301798462740605048893943437273605273817784199636703856896641763214102698649264294694022987795092676363577350308757435455963792479656797085413017527491606196010065379745302029226006158867349670433512279127680164926704289509124469684706486177123464552647306151285526973116487531809014290167773025490065079068001184216035111789647116259468575830694655531985270519516292392504696041812708270778229243219861985558873834399913418082100436758873090133834656567394194892232735091653557339433161537612985209730687629949704187981646704019739084993067410555753453035871862549130401528201970981212906138677567306199647835845422910916349338067834132640404588291771141450006049366763705394673606968025850119747173490510709816061448016015487645671940553147276165621764221047127131696055042520825019907106167230018532223310832944475587060883359475001648677438699019537674001040926787432066430976501279299744408139250406472210312096672467481769713044516700843856622056172719035981104982726020283376645285972989212143873309273539198812152564473772538828273410484761914234850415605720520785440115576699771566823443080956537730991106613901359005879860664354848663982377730428701469501339187158841276239301347879789226340402326)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [301057360662648111432374784,35049241881443712377145271124761089,256318840042486368486103554,282916093842033505268505091,296215310875440560202357254,295005647204103770776640007,295010370201167567222086152,696981373615926269470767868599715203160587,3723878398533872664338930375181,67797524626382444011397843746247809551,459410703171492704633395731,24989127097901136785827550743796248,232515751771187366653809670520810203053064092162536500054737587461472430496332,2436545286334863663240038783565,34978125583382422362724,274495480114227357747361977199469599333,232516304045719525401095011870171744079256418013402070674874402733921289017968,1911583752734730963988171496049,307088411101201899805121138,422945697007550820543708608875246141886946717403292025654697433791,232515751676822616403130703392170277216940862251818695160282954109580003941056,162184964348604985494857252019271506625,205376111180557190199366586613709806282,33832128924828120125821589575047883,33832327020619486815331351280917198,252570520227581842450088018393311910612,1904773562521570637431335397906855379140942168683345730807945634504989239282146005,275656338476170452218157782,2297850062753611581562071128792,2268149173217337386396398394089,2268149173217337386396398689002,28383378339412988954246815899993740108380387874606531723119877600407100261,1990830052235756898354532096871,243021246520722781740604265,2047364698541441415172483304642159219186539,3109856503120181183866148920172,1822468997524277513190264511343,2297839182273679124903813585776,2297850062753755709945628728177,253908023169185270478725872963636599667,1911609144309572031850236910452,3763488852275532122114085493621,24339961177119318538453712347700086,28383378339412988954246815899993740108380387874614996565724972980859476867,249922448552426884191353136115234937735,1125472090146976587334541048940471128627731409701837707,1260164081043365354423320582969061690717506918068460438,1725635716052277872317190557748895400794567013075860139967214126308249,77466366885723369278095657106457959172635198102470,92085665475806835748377663921159138877670012361674,3138913080782296884302281876512461060319730860338083732469,4209140012420629508509377403896,3050430545678850488930243746812,838175584487186034008904463621330216266079760464124927]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6870884732397284196770813852387817202015911640325416251896754103526261368751194473297808697004698049281050855962758309182671113254424836661413492029877208524962809726774751327941115467192049387860542166356571084718603331685545269177403242729619026053732036303572702978587770473480034649802114518869831096962051643303036474284877492055623818487590530995601462066588123449707812648640899202781123186887413177845723659940825369207227157763176897805838130405672927527493733755786419375668668364583254933716162007845237808085512426518744507047483177571388946276103582962622010425926451336835636788456120108727605259715631875981511579732790363759743366291215122501239362612337711343965256944860485250896456345387443905119914886438419274947666303890843440222513027776286335738477159306295901910020257842127232502080121232012235904162367843790031826191676107054251267017136733468033279083833342846802418154347756746657798585955987492447504000607238013223114025647305234510960582065304438465691226320338303819385100814386316723616154472742034911420237021700405930454301464843549491467878950096369846448240060204375559149944955745856116969093367696930392824775401186371348086709331800652500931368367622348232754822425054953336782030380344767762718325082959606245921189510813272104868525078395588629636006987753681816389102328132328950370360027333773843464390147994162601871784554093121669986224670918207764385327062531292531230904130412314387347556998944807517222450295406555482437059991926688931746051706939996539768090869287303110887182359313194725838977480351100836508392527306011684703850091145941724460894642588269472872796552796826604442761537682883329786082832784194453212003749031600400580239777996229588208405538306873713588839467723781548827039794373916469711775858957782909934971689225278097428069401455650828999463783759388814166666484303331628226587234973095639644795551107446450520286230319891837201841323681204508968307388313662003414015323591727121847141739007183431451057931417017090803012518743852066538447940007025484835276247680405729311963015033259358612361258963803936222621966381165945815822276435412193627087639579276161523679869156256213424954240479626107736525548429281310888589201125209958914516341803224578102118925440919123837442746341857758211020313851700221574275201115333050882628631327481225911082208239591299312907319962331796455915387380849343909113746032411212958185420940621218555762876582873583085460698508071053219048058480721988774873805468898575910001277816985078184004374305547039034312299075798099035444441365998986945609618506563048079968971264693545073167619618175374800512161892503579341092994725639457803036649115214637300498670705309066320355778286359315178418333973380088303697711327194344852901671405346002150206095642236301567860925482998412733626219026176798933539427016778633350503048701153354997210437599625393519182811297884128705727714555407652616245128985703905782053978961571107342250920025764254526874485609163010579390166)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3464767863697874628203957019042204603073777816724430141982405859646613,3723878398533818590357076352151,20284826335851861729320266833140896,37634654943364911504545,85080734083975374691255843334925360290,3464771153100419079174982175247106946954151356797236433318596245363875,35273525725333334072484,15416473566350498960768513977293990,1911606725867474862646596967592,3050430544645670673623737474218,37192960029470452227250,3050406367162404153155515980979,3060255481682175350000681491642,307104349556640688754138301,680645826161727554313344410589044968660158,422941478942343132406274990347505516742623466133670413023841787072,29518339688731844582593,33649113238778796219586,37340443892473248226499,51628598485739582324581363926028137301771373586544757749226693,47815762257045511871686,459410703171512495842434247,276876482798848542256012488,3464759633764803591346394341036285469097797581624350956350012137053385,297430878387744801109089482,459410555597586292834475211,372357417537512892522470604,459410703171527889005485263,513811036672437910421019856,279289021235282238562311377,233347625940143951204359378,454574999820965605759786195,251485055405562098671164628,1267801730861713414372449492181,28383162628575065184545472416782834879602209432603282157704290706180709590,1238086335987229865071686884567,3464721779927881185240590012501387964960993224933114891112296777948379,23041778053986333224013949181926621,10142403270453049909069244167625950,33832327020622881016240913838644447,23041778062452503310179474363817184,20608176124192823071773857920720097,10385831800987052239343518724267234,10385831800987052239343518724791523,10385792185695245956060604315507941,25070296340730316931745904729922790,10142205168611741242949953351458023,85080896363065285472934564519535353064,83086161774936595842370646887915396329,83086648750910034172654521025814076650,277154422972770233947747054236986678507,85080734004719403193737504735049456876,85080734083962073113039159651401112813,70456386216586847059251190246918003950,59819560017913150879960194246011722993,249922448552422045979533735536020298994,2047375332365407684828060050250197219024115,127827554238110219836215090377607162440853781206509138370602793704948669513506249363594484,305890702577699229794442485,232514095230736146781575258290107179336942755899297418487763008401909994659070,3783299521305122785448399150335,372373504827760416759913729,28485195987986680093954,1881890118967272017599482240259,281713808976379604833344773,461847149182795861154798855,24340129601038615233457584094715145,631639182581701491216328069953291956657418,232516303749110740698097728786052186868863055796965829072398503149167680331019,430393531643407235837730061,297424236695074984881855760,249915472235478171782222496343560494354,1822460533715320677875035839763,372367009952535204732902677,2416740668871193653455987449110,28383000849142780045865715172833249023671276100540410694015356156255837465,308304569071606643158719770,3464772798403741235158940835098284944798655960086698107036285640547620,307089591747032961061231920,3773388737547332177506926927153,3763488852275622205095306239282,23041778062448813961316353404706099,2495915633631286009389040672052,3763488851832612035582506212662,3763488851832612105955277446456,2436525943521749829174854393145,276871169560024181851692346,10304424795087642664599623622663488,24502408684908899866776931010026818,232516303910898401510629074309388410026927372348999737248240644664789449481539,3367308141019678070733075488070,631635859755516942799583328910709858901319,37488251812312496774473,32322569069099636366666,5709682301696517132684382194459074923416296780,307103760629918017554521422,24502408684908899884795727566806351,308312981777786339131891024,3773394791769709966293831425366,84416120086088964778120943507185507681,3464762924171193774727714313927351492223205823939041818743679139356002,297422760703314519340653924,232516304045699780551806847027984071625717991001542931908694619464945385250150,2297839181240535336186712071528,10385851605610567035968202602880362,51628990816576145545629343266988146114035039303995888412040658,301050276284162521898819028,85080734143383198392956350007671037397,279811905220486822755186775288039218647,2525699947904541684425098730968,1911609144309427916661892881882,151133585647605209121988059,577745854728652418353199056501489874123854843792956910,3119741889989765757008771227119,380830377106427428381629936,76338777517414509705996549692249859780452770264644422832856575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10979918880024136313460457782670761123253582958352847145229652191586256545404344885667200316014580174156352064860843099175325349782618530191881972934150519748290514345776522872021123643127382947793408957954654652376992012469496277091966918570329468107625878997872694443927556635720849964163034290894919627126543882690768714111340633412269403724565389460579228610409520570115526745873258371536530371226055759238556637331422643149385767178766783927068966492231311010236310560750905888585003507264464926911568522151760402402368727639161561369057691538351684594901744566927184151060995926369604239178931054452182889311298594068886480303384146782171587544661759824983144964414644271310464497423513201455573200310189081978154496066987260769927918428246843374849489682581238130731749447603094207618053706105409073013742166181853436001732079080268786722678231382666315774536517706526739034953401099431589189286862351530984705562110996106157151330097746706712151731021922626342395520955608296357171620814100305783568781326992408726715813326503315492384833223076164378896091176919705215827987295059589718420337359160559422103735551161854929832843559379245200425425046066087233252433979017962465706790164465510634958577747866460203078577286404015165037349313791742394729600565484675982229224765773348785556153270089050685567528210879641931051901841821711606852001718530406837965294117308491618794409318825129353729538145797230122302286528572436641328606591204407779996894416272822052218177255016053761974814636420239578286439145363071790980910884693781771286186886179713459281471741436478196660443939871329597348467537886599591875329126859403515729367923750107688902485307920611192983430837777097475042201176514674070352296891178624344128095039090737921788976439267222047815768074659279316784415413158019001020652509604242334226070617137450433156445647032454496203315475004919479196321095485922614053861871488239789336873944453158307542817937105463714434369626027724396868122584313579985546317207359842429359119392081102721753454141850148430053653927690712790043005688303231726727608226860469123405133127030724815728837073075005316903629726075378572827602803401333983206353734155677988124987219478568747570140819266021569326112770214420240701396792972892843452340321644103655819172898787130202862322006665014306074814910245730867732461011510640583131292527387446641288233346655887431447056745496432420986341703580323004889608977427893114225656107863003273711744841429300356254396616792777087290512079634193222228228167670807292095099654156211013107214004406131602882666366418140719469036264115744007931144856638780457319781284079165372023921946558769994239712640481851154744437817583364498616787306046502961823629984376448312535166245067771721403412421848862248704295182520208509438833954322730666523918340405174257031833948994085458586375413378758449402640348699399294705469493774941454553010081902364817877730787037729358540232010296501140660330696002333006950651827489010406287193181758078300396259324443820491524836594720866091217982885719864681566764187797118006433439368686349891219415673371890306171375056208383849832788672750772413660196412041490499109143807106395204634574551439350038200634127779220547621496283519071234660847352828016264394063463270823041897349006469)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4278471909355921905637561998867,459410260377623521054334549,276871169560024183193869910,232513543023577521607126600168589609093471155080908668748993411628254981693016,31073909396492041102154636983475829,17039707665120274088873382851348301961787219576,19797969280835569518415182232166009,3723878398533872686337485446787,3050387024349236269293706845829,2773169452988929417928004312713,232516303910895109496932951955741282403809437929272558327805883875918005837451,3783299521305122741461758975629,295010370147117773816503952,1531978879875403529787858181654448451431403814929310985391877438977676862648776753369583853201,1904750943344867634936469728207205435828369304263473874907364978771901020178095764,28383405307589187858370926577352007715278493129167183781998609021846068886,1257893375287558382342231793304,233349692191672781339008667,2436499347153718307328715693732,297423793991242610278899366,2822606057120726298712267988647,1904750941246642380759477177158904760048881836569664475214955881699908835917045416,5298052459765330411880590815244196462060152395191695818880662255050409,5244132566431029132291256785070157200712878106346614673918455034551978,5405892246433932971059258875592274984754700972881858108805076696047275,5459812139768234250648592905766314246101975261726939253767283916545708,5500252059768960210340593428396843692842974102599279026226258467266221,5338492379766056371572591337874725908801151236064035591339636805770926,5513732033102535530237926935940353507449249550572020398729491137044143,5351972353099631691469924845418235723407426684036776963842869475548848,3031252380973716833151896597033442216194439591168539036282473596949439967721103028,43401645750397586734125799958480522762048854736693099375253137272918154933,1904750941246642380759477177158906221550540945544390137515108680684587281035697846,1904750941246642380759477177158906221773586517130970973326710315782998621837008569,1904750941246642380759477177158904760048876395375350636245336611442932962302238394,1904750941246642380759477177194826643952733776350256570314024414348693539330924219,56377825827973983313596,430406665797251917004545725,232514647329952953960940605700177857709131368631943637612467877712817688157886,308303093241988962637881024,2525685431496448285460955176647,233349840089919732853710575,37486108081297682374384,297429254335577019732664050,2466273990020326920764349259507,1822460534305670535827316449012,664292329748109851069134687919590429302517,31732093114755835895542,411052931922660649335398135,10385792160306032874743317551554310,5351972353099631691469924845418235723407426684036776963867062757957388,162184315222353895374032518914072780558,3549170796561997584,37193103907133143949075,1904750941246642380759477177194829567134452516686913038156202778571852233669025557,3763492480381300654490329718550,28558900518838481963915570269691672,232513542632646775196263960769503963395793995539045836190253756933226622263067,631603954388920033909855359428586725711647,28558900509164714169720502517014305,1904750941246642380759477177158902932591868779179169978345893239869879513314893610,5500252059768960210340593428396851669590311144440253080378175514910507,15603905025985516276983106082370578471702755136899271331338028820455736815559766351660,299849025210910246934716234,37635645818847963881291,28383162628575065209125266735463876423710584739551151811514288130571542348,304682955638128525574446925,3763492480381408787072150282063,1904750941246696305592137610885323760479890032167692985022250538867522072961523543,680645826161727560357973508662190842191708,3464762922362628336194896549606098801704679553433936949979161426304874,30830530399284500387288126004830059,36749301304219057397612,3050424501049752415786249101165,3464762924773918233758478650974650583798807570065672796187693153689456,2307781390870665064049204207473,3783299521305122723869572931447,297422760919513692418056070,162183666145628870042725544627421126538,127826036350166137356446140403400937918895784042536069956590508958700791324187945409617808,295009337021345646195941265,233350430385732287898361748,3464721779927881173266871848756093108789302192886101122853107496558485,10385851610443909113157686997589910,459410260377588336681721751,127825671869992913987023970596074418797259363468043849572995706713215436785026764149825432,14118062570362919285086777915645849,35126762546024131370906,37340155633507915407259,27747164064665387048860,28485069849815329578909,36750166096499361030046,3464741531808479636785335988376810897739874739069065879165409760288671,287751354254497071139168160,259946208121448173377920929,461828407164722774384025506,221258367852090647583956899,454574852247034997724979108,28383337879747938171012315928964411082031135633081289162344488863050145701,2812717047605735539791866273702,1257864354426267012416873897895,3464721778521638736058750816668212137599883440092887900998334700855208,1257893374253856096694876151721,232514205618219670862149027414227587402722801092412633339077152511895044267946,10142205125085246017967721440157611,10142413177600879592782470374498220,10385851615280202633383372511420333,10385831787685473950608843332296622,10385831787685474004658636735684527,7302192384999163925776390898786224,10385792168770284481455795869622193,71786750255154611560057517348058439602,232514205618186760168400836696263446972056022320562590756331300954861334863795,232516303749076184499792213866332285842007648195084402801127959654246953426868,28383000809649264525763350385350429522013797688864073227559168378711252917,15603897600816910362237067187121598567133177194870872798907694729199161030372614381494,658861771611115532760543810088627452714935,3464721778521638736059481879768107713488334591666957601915013489401785,1257898212762012445133373874107,28383122180425532509004900206600680561170854593141617573290255554174164925,3464762922363118755722619493021611042275576702397630127698839051083711,9817646992405739255553899744894913,3464757985848956384550488248400283196718996586952825709482934579666883,1904778086312529754636862551246155622627826947637397429097284836931214191850069957,1350394637319460898564957717500716497248199,1904755467798488772766762907567469777488428108443906899643170341685429488131153864,232515420325543795307627425213295207728535653715741692744365009559124723539914,10884026937243897532069148304969246812118622157,2268149173217337386396398952398,307090182457185464495022032,3783299521305032704646066970578,31288488529444641349588,29856974723800339790458168640315349,29856974740725743986920746115440598,422944692671219279320666082713594147217639614537877210756067794905,232513542632646774995053366352405143171340244508607141095357054776159601106908,4468072241212071902,301058835699517911549026271,308312391463996776758845408,37488251812315718524899,1267801731894731082500184088549,301051014171944261736046567,232513542632646774995053366352405544650096010391964233769493065393294289346536,4209150892753042071183293947881,3109852884902137712962876284906,2357267556681259363555492339691,168830454290045789511518027702634717164,3723878398533872721526152503278,2525657627235740884918936084463,28383068260527979921799345427266797599872687549792360036949292042763542513,276868955662447781113241587,1911609144309572031849968476148,8578300836267752244739717870958604659376756139885331615207370327326901168353240787792087958986751]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 505706001566907527907389612861011674225236322350459238196568572025552706330632515942164702792449531076587980547199702238733475390412192184835486179212643999638939297306274041605802779407152825112396759105534137409063765237016721806354101175834775695009365949894180283237140846137393797190440133073707162017757337532840103751282071086020571830487150841522289958041963184121399194837735692577477294452669153738254286607543752042136993787023691101147480593196282544393879108901131607888115807606500399695758785376272240033378895315775722141116192404931596392608936726185207159846923912342105859468152890415708578801749443211446087370123794858823851487329286608873763396980410031458984052812866533017105836425250926784165300997141812981354699246689308398592086161934647830155580467629605619818377632783421775409763517813151895830446428124956900676135037852477863454720626923927172900830964683032697373779215073478990694200486779397078402625165789020768302773818223821711407791969420727024769444222463957051784301400461811845397166094486030930749241768630838348232477102894546031606219163306849399791494645241843205058599514050974715258380543495064142325623234803357805058145927865715706864537233830104917430896263300192122858269134265235812655809420825534556754799239763096392279644770613540617740666161613130374426132515640037143695719108083269085201385528929252024050450979926390557691636021416059617030998137328669916740282227737122333744356012712052712442301809597422004002271100582956598294804657860614546604111571696990389662635349989486253334401282082963656865771502613649863660763650795888092516078501846767764194666424497298108090257459389051407889624794651219096653727561822412396133593588003303581689470455512083898407031326311678005991218777419297388305572954021462835190917808857465768809761677321495023497400255815940365136030772387723472000863952554994996729258572210183157389981327994823898211135972914418199973164577398776054501358290545497850329353194397578355030708266150394881198083633339819159274241837161298834704799035763521116525493717613052505956336350076097839646011081118979367858011211434245403514977262073541931250782201160414433305412798916330805279164279473994415738738131449924753988481223852393188240190100415364856261243100700158600334211695156005745944039521445476160844165725389696362413279697024609115192594597401178367197099132112515507219800379479842596928268765694097753209606626563794252459795519296999443372786651746775814598307507762383954373508407358312041015878552275771931157143692034534337810069874891325300134592703518124257962583975229514326806101822644850035768793048418392288976414778757725360568497036017092076777373592374799732520313421287944767318291031989077871988467596622987650395561630288927588292035580020221526275926924743279595716868048238988851199413826435719966917530589722895611810011254383695378756415670723077859772984361206536531198064437333065735534299133409674726207677765398450537007041121205805679038619280028391694957931324648773916854902849269915041481635996311437231903017389999011341120837008941556334635167621573244061986343540944731636227979233780213838796626566026445153891980498389549010514013983431964207664892992824657188569028790525745845382106803167477902976166755442320139878944255183248038675534596542051981658833310383792176427862068982303246881229225476727179061939424575477668032390673259202000655474545136159557809084669183796867674545714596653955441886590085515472859157048060797562115505094280807549674499977699538922295519366330281747050700542124984839438700472281492917973060427370727964)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [232514095190279767717685749664176258220716942214079141383273561635328223518805,232516193388585513762625027078339288892578360408661298654540672547249722925176,422942282264152890835252769770455635196411872629381654800512753912,1904750941246642382407794366623776468138344411456106997855854023957524492334833913,180784176036588914836150370941794525437,696981372966780196834089125914584296235270,10385851615281973592885236000530695,154206675261193696308501428277889605896,15603905025985184993158460135308781603421365839677553029030655333048699425579957920017,3464771153100419100127069648022931182565566033861689848193412196901138,304684285605361614123311379,295005647204103772118819092,19797929666754311359293723655840021,2971186666981141018193452114199,1990830050464581201713596866840,2367221859996695764190116356378,10884026937243897532080031589239174628882161949,164843095772086630362388716330688979230,259947093583189105867464991,742359532950981454994478303237598036263314742976323875,222469359995307095705198886,2297839181240535336194228265255,70455412472758985807693058785398694184,127827554156591684387191169860395002578451234841353618294937177070833919865412568397291826,2416686261896018120989047169331,232514426541520740199183136343770935232476256997668590119915246857161731907897,1904769037736530873574447139051393827070724557294339437922290098419724040078270778,28383324388255067597964714157833106573803085919190871105395586844490899779,28383270468361733811633561762518911786233018667354577257510175808591143236,1263279692931679371526087973231216596951366,127826704201896962449084293527491305437833087476579825414912657327959425330437249058644296,15603942059550318759637023502491039019886450220969985951724575422799710096376477425994,379621155166037741365797195,422945697007586747177269703906420116541492838044784340292259455308,252573928227026243896456886648697659728,210376116743724018434482518,307090182313070274271420759,232516856212354298994581610166502855580725633952090311760932242870336776216921,24340010752750362258767647353643356,1904769038509566907628008894520142864647434086817345159430553633280061458886336865,1851340784626054464984206805778353072546146,256317954436414716794020196,422944692965551213540629353913035312837571146088509603657867764074,4166358338220636231116740091258048087678288344902244037780597247876089198213572348195395104443777181019105414965882986867,422939670229692228522350661201171248481394201923067959805685965190,422939670401352682283553692475109022069006612243200322649428763015,15416473547005324375427447540621705,83085918475215905487503445102160290186,696981373615975810048128034555024592478604,35273525725333334172045,257528946796050267701944721,1633459053337307130632313672755459929153939,12668304256735486116555657128088172229097464216,1238062155109366094078000538012,28383337866582896615963405814917962057294748560091040977597303386633839015,24340010752750362510993420037792168,232516303964813357326161911018819168537954352604652428352257632659674003579391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 40906842492983509404552075106598016357020539599844391630405536729955839434012763851469764221269165372358707424464039018087087771296599431204233957287929524874119029969896851065256107489243965311651779097205351687333145401033734365793336713260710622866634660878722528723962150710832488499275673001950287965064568750827742903756950065404141834997534791255046438186404124135365473864747087541249939149597870677341648947509358440686995055450189873297408021155723484898339014132610453663157548223000292186622241778908818066452749685044311347122833298867279381929552590232429955636062944963371116107988502999545412220867687457180512758477669360023287840084911327082020274963712903055051506777242004369759430717017033972789798452632357495145351513958177097713797003661383859919688453838861579094907627617785949299632356852453946786004358513270851329815022517466326104131544424021868567904746975079041683743821732099435145638194430610410157054630979667973252312037095910798327935572685487418022686767071573008886574762659808697126414678811502288216243013368516704566900922530302123386799893683173376759131843314095262677915854209536690441517205808194388109685339027593721205249723820016097871771202517751661475467321289847158152098350784913913690930777290696612621074195412360059674574120433387610903281596676301934368377021487581370727504439261045458953033336635469594645550094389507171205580736515785441949888733109094485396536780239544204954263986148805236525635681783413138203910469989694686746937038188493311037927640651533793841864801752331405625465591723062687354699536987053963888260305097955916767219928656246033361538110002196075018742484603100512433531230940579550578373727824385604442634592329020093485329484332016753258210936662683660361667214090816744431286569228413585832157544786875986255621364878705209556371375209175736678376145353507816553209102788774889728956271427975323849492128743865221158606709748848132344185501985581806885585509730155881912323702568522837300756974106085919209803874344616591172632808284114294032353860465991043768809039320092934039765368593671743186652680999015044323103470334515024044542886420979078556358221405255208138777040671650423998700648896169212075122813211678812126311848283295809159920460783244185573307081306660950443765707416580190632628354840101193077138465245287921660300527562291752638277811351101165625291415316279969858794654200700197054053086109353860725889787779204200074181628229593463145196746035792095444929382552693753177454805788686683292193278398543225182078842279790978618366971958064463883041413755551619260768003333114346108141803484536715769941003640656269062043236458903129590388160648035096497146040365093818299547059085039764147832245791675886707873109156532793309994211818287105604156171889396510990226476898822548008497873834927573337592526139581176861295222489889423377395285456417976402011624839502321648214912856844425683765554712699786586438895068887619361833182530162996787984100538345957152590687026710055366186493242808931873998364)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [13381797511096425433868066978329768670828864042,299847252864026972618662465,199404807841017963975164590217865110083,51628377713585477114544758447408322355060669036086902008488664,13381296564939220014139919658015037282967102169,1257898212318335824243342090970,307103759260823715799802589,299839283870492571018404574,422939670229692228888350578520382236298005315382507061285154628330,85080896363065285325252525538802049772,2416739461273719729719708132077,2297839181092961383599183143664,1257883703437594990024479646452,29856974723800339592255804840256245,18824027328157957710540156440847094,307104349142298525774684919,28383000809649264525763352578985667854229553563951329246747130843965694754,51628990804592197182698496424999285500665779265321747134980919,3783299521305122776650426032953,232515751676822616403130718357947043485386744008296396202327575277005782295382,51628377713585477114544758447408599653629468961268479412315055,51628377713585477114544758447408272837459097620875906043519996,3464772795389972263431149479404858598028704945091734399883904707634175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 30143558032288173885836886196411597923744588980652949432467813572718903987387530229581919673969381263739622331969699946631271809159501850488947521383343732863912450588975462700387940482804401034380913399907430898964975398764292287381739286409158419146558612488348482577795523204888439390951357102976095511523668805403474437847193256220515365619622473920096484760290928677843969984540156607144842776728790919450251672411458349598969537586615792663926186934393951205159732334865753797820354021098289763778342881126176222147320268922775033806648192810719921873347345493257815446244222092152422801274378113938258765976226798553723668896494582347381110287106922893517039116702054935039179542314351968069650156292581201877657712180009255711151253252225263596439464875001883707802965015769347641525196019633398683910906606821505345175240216302508619831194102800698791227865857125385591891471460125626413172484362398844070206444673083509387778451821215464384781380232669085927214854951852768853426457116161353505505497653833876264661248767204580797046491383215224569102493202606492012558212296968780562774308492709926492231649432146141993036066236403780788349028943220355775577573379018023115791800732853362390281294908728063053731918632178957356597729555252908863378196919488728739086808260679895161928113878771184514301722823335939017626033617581863811082851222726119313687428984155821683832036437862479973943736911007707477328838091795743882087421061513476073828400752940093877254125163562301245901101216165835648789445525992210707921440826738077714144268822483791636079128431704523669337305568689936666415489870509925072600644848900078671833244307230020039734158130005815626770992874169955243083215867200424636210952016485538175439994256105828386003230054759028086059005441386065449527262331401865011593830825089527042608123980991608891208559284853737953177786931806664771541686115772224970186623244941947669635202728711745455497641269551514686628665572899993003284699874984399444818977369587188363297230188029795970026912753649972183340997147438695266592865914622477922473736761103151427029925305190575074060859373098972898917908778466274732389616655927451297949672755009474635531556411164536741199748420588512341776555698727702308793127929840451201056891030736811764700374559347647140294977068832480867357820920754296815384151975028143785611321681011725110177075748838004667263103765314487783587672489387997280894339797267933839663035143041922096321114905427827959972749700744026037540630038158755314388245957044601341792197947991425742478724535507238300766169832600062884617904664958976580991902737718816396010175240829819644159242688190038711615019979896970292770340744766598954033461844710735194020646560410172997315435598931871383058119075206924840428327018554096945823269701879470054372659818269811245205554104153063102548964330254323635145643649303182876031871431999688)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302292201365414686834076958912134215511288657166802002998,1257893376615039324939317617722,84415389364680805607074517873792263228,328834907061401578908132414,3464721778521638736055096750364461407986986220274446489376684694316095,37634672962157171811393,299836627539345956842382403,19797741476890780271250157168895044,2069085620035798989999774815437126276392009,10385831803403281015463050269533260,28383270468361733787104651084843182952807748420959179036956097727818015830,77104392404992857814493172601720218711,3724005336778148101696511550552,199392961962955412395102782254962549849,37488323869906534704218,3486185447329408450459689591899,37191446432922193011805,297423793973223811311674463,280497946928776286155482208,297423793991242609478181985,379619974628471217819821154,85080734143383199721626390246577939556,85080734143412216007620714575462933605,2476177509301538271429877998695,20284846164661863190820631143326824,19797890041791246993900453969011821,2971186667128732985183248458863,2297850062605929531583268168816,2466271569954772120498770584689,2139393737577238715814478750834,28383000821169202669490913748009786998324033843343367700455096583739319415,279289906697023172663288953,279290349526967332749223034,2287946543324916370087401497728,4103816290599479792122311665905450514641462406,3773522938349311086921941263496,18824057038719933631408865756587146,276872497851709278186153099,1904778085208263815826469357033264123985101461522603560396125378788575061548115085,27585225986601521151314490605479054,696981373615817339209939120385329359103120,3464734948785153875692180138175562260217460843359316497686770872657041,1911609144309554017451727430802,2060165572996939028769177805973,188998433555429616513428435932827572853745885178362001973317003957437064709612867424494745,295012731564574960190137499,33832327020622881016240913838122140,19960000754931576289883107172820128,85080896155065975120181635654026568867,20446392276790151813881690279814308,2292222449743672630152914331697530260071591,696982703574049205384822085774369082188974,1990840932863155212413169181895,34156647478486546852604745595626703,51628966284663543328476762691446851104183683970591172649723186,151547651352256277704899360948865115446,3464772798604731183124226718560726973666770536983308458411191046678000,232516856185394352327430970373297342131038900849946908855280847618852871644662,281709381649680333206660599,575681117530551028556285064243478853007476663897048303692541573318741535860988163362838093014967178929661,33502710378242754946558,1328616569487780460459430880849096363025919]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2392898318295269055516191250855071336482516328142983822534229224506410522065673941675869887856067318669509766253889448759432871717150893853084686814408539778670125743366224354674643412592836145089089541146208399720746388012885596423820032995753791400430152134771091885170054328884764302912470540984877453837855682778510434560445179090997993232940253735745597948114125758941145830184839390286938927081138432804231660569658728511828876989476153431563335644906944482700492058525272434480402536546539454893846609282423264657253430545813322735403171620547737291023498541204071104224018506220696255947795623642336606596106529259787398625355294144022427928337502359443157828732091900774923063241413870367493982728389189595642859767551163757976648503741418924014439366023795871811890849760249746914998927171335563808091136734037924744614532860360723777504277010170004796502091737635434081059031880556110762327328034918918854629429682724955472549757946153212483678082997888242631654333562872343658448091422064237793187747415337851390261965374184408191269529700894272351799559357211141639942580086767549410277969189497651875149917422739533837994867954918104742441851582284651611592757735927798311677578070571956935343533637484330012593325935752628876014820154418245356759207725606870321286440752453446560312448662206575959327864225004774508009710830971103469865026922374954516418810592830614973014281866610695732182071703952042167488749814620333703891631601705004269837501798272077326457924594800025341235960015323656406588210142652650164866506172719872971798901893897724266544307230543752461272001064882495382662973798634949071569888437846541902079028436678126497026552344324127037132437567875913119691647080456498277932365898101049787728318849730090274962301176742730499361804474891205515079422526280218775491229883064213435956515690256636289488504317174270580569491163378667161417279379481859447784090178511864832826448450775040648306252385189453853640905710256968784526691579197537401190275417627869581511925522171403832567510259210397933897871224149774592956656109882562493411933860022720360041436232059831443718019354072489122547240738656862585589767180554312187289501899056650972365200213574015922742377897864527684758237548865865171342441670635039800135291078889675254839996129748254165986887992060672385838594088638363449261298695828512688809730174686921586406556820870385609919443279573434558574522856289841874923578571519308235358608649527760009512326402604398027791901189028835128068701048535733359298233263497176490939365431832877859529996812953738131989684677083752283872727170036818157154004783382029723206086134220495406083143237179851291703281664504982980730487633887466232984912477467588733760115236019209409935669758989593934511907066273392355976137225314138205217417759712469403951953956116764776415638798122016582114808214579698819097539543053717229159110890734448840405393029929135621009264271885232596523702086728038866210204609922103520313333383851569114176145413462411492856462558905601471915829241517630725817928544)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [422945496140241408815803913590983279281683798911290937364006217317,1328614573373760725557338478020887441417832,10385831774383895787981550281205693,769322778486989097513925380260906768769047926021531599,459410260233473144847771600,422939670229692228522350677534724292848296188118618833770111215572,56375537992777484183513,6302199411722452895102895552538265602891939117630927906787,38771990612146808247115671029163512462209115766965862539896831]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2662441912403595375732484557650768065777908876157910763051556798408369643051227898570121384792586503944784995027326652094364363548340345735564229017716247938786132832722006559148411269421334597357886776023902864608452589579277114831088158274774394827752618881334238634134014516213442220174753763314575618918220329703958292052517720486985047213049997957560962261138864114148419213627068703986155772090426192778916173968124179680799436409140696540310326372563258809056379796840084098335960846826106646874795771449261303101766467696995513730678495177934268030042674035694691794119626687689092771609424618541577442983811721841753392712041881514069829662798357537516837859379822162056553728202078987201239614494172321627465684353839996559815989879948700041736561359088481217972172371607411806357840812078805022699831352897159625100400105993790000660287085710828257242914062376433081553668260894550275968556391124273385098610537744496123605381988643872710243210422807604100580874435435061861816228008033434742050645833763960235985687053969973586595089449698436313942252564319695650573978411138575330533955719275431451741557092900847799594195921622617068867514541125412441423788230682076902058291695157188431337149066652253664969549497595920056659219368274090505250141892850167644470175269936520842444364992847406176859585777937165964764718616538452223598304929125384090409295069254804409682143123202951782330859270900198977438886913487921849423040471832313498522811216348125623676545934582229104057342523291751585480506364309162901018880976282209306913554634201827764667661351821915642632268351652286215374581562370474988053014480047106166577340622021085413697308542066121151580632510000753328175541345413114970265999338903217123503919013905064709189085519929239805889297381649381217011855448126664146157797325702215350481993330601760365817544343367054859742465110878336906130934950185517539186942635879877108991822993527079624917681735218750846937483672769530383233748649687832060812856447811464040516648618168257882827025718985067762299093962352136171251425744235304972023570754431098720389190212022434881162887191795835357397522059358156105757550131928540236716138924365277729904469669331078966469038544988065780405540059664671719890964843900474231566831595272278605452886912227243500924088732823574091354899681303294124801826414983048153408302275968852368142503245025755266305406573796886848651352411063062174000659547998183796503538868978967028793899868215203815947896780553623606748598178868360903991381249237904735095695306098858011250672172012057294093610521206334060827078343705663194205289469355858305264216105367659965920524584532245222879154337075805540950827139844997883422154402706992248820565377843098655090325754756838429145466162042671955188918918263844782942270986629547860683070655763528384343412762670430750885838480730455247196957)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3109852876785516261938224769081,769322778486989097513925380260906769129349092499433720,30107896884559181424889,275661653156333624854227194,34535655960183509002491,304677201370999989695064316,646734919404947560044017433501488825935077196678673806015705786624,659898955863517208381257186961947629974939083603742444922494658817,666480974092802032549877063692177031994870027066276764375889094914,673062992322086856718496940422406434014800970528811083829283531011,653316937634232384212637310231718227955008140141208125469100222724,422945295861556961450678347051050123068488669278443354404962085129,282916093842033504995944715,28383000809649264525763350384815080953530635260962507963877024554830965004,304684728561435151879809294,2495915633631286009384742070543,653316937634232384212637310231718227955008140141208125472053569808,28383000809649264525763350384815080953532744690992082653241827975605430545,34977837320018503051538,19797741476888418943878138688874772,232513542632646774995053366352405143138655856833394772747301420882553651472661,163510703383652418382148109888631777559,2786699488504505028417314676695093355343594837094373207682603208410056666792110368,232516083162851799269474023573507860989901340797968726665528155304804870433058,2290136873613444843095952100917482365610101036446105761614392206208713932168669512,3763492480381300654498920671561,15659694097567212688447393966238031,2466273990020272877568820816208,3109777922941762106782305298769,20528215254728510756178784722495829,127827493566759901712533493100505295070836593897866911947697976203249796634793794998806871,28383000809649264525763350384815108180774477609707798706442467276298004824,645089414847626354001862464318931475479658006436027672261016594778,671417487764765650676341971239849083598995862133664986824109893979,651671433076911178170482341049160877539203031746062028463926585692,28383000809649264525763350385350429522014446805222526761236786463240530269,5298052459765330411880590815244204438726666837975231515043937265822046,28383000809649264525763350384815129958846285107937200046276294862256089439,28383000809649264525763350384815129962169923143550320767087222119703423328,28383000809649264525763350385350385963212456946823843871157898617707473249,3464721778521638736055096482564938964068293996174472824054874984982885,3464721778521638736055096482521378168804171125652887236934302372899174,2416734624242149630103517407594,2495977296375096620244014639467,232513542632646774995053366357521112612965021922890304115544793391785822005612,3109777922941762106782305397101,30586943388243852857990029369289072,769318393982060761945907591453711324143160339169978768,380875801507919948274864706231620431265485252048541123658582715639714743626129,232513542632646774995053366352405366216910503484039925191739734938271220902290,422939670229692228522350661201168976811904511678848300118528928165,232513542632646774995053375347584843407759271713663695033689301152027563141617,844454040707306855761509468919046472575776144018824904473359345124253999959480620270344116423817692064255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 135172482090098810765370341829642598368344685616779496520968783639647241232715911426608591148905910147352740059911920828305994458356110703601955720996927765569354402253611367273402832963055804339496548638854247335073414452281738785633401146296707856316098014909631053858047687308783290585849850224485548331993092068366010544635753641509580882721800015881213760412360365841749779144934821258174641483852589995835981873981904390203402400317987299963503786422795125342763819231751154930931014637708896001573123645357918468109332272500848186716217802742833265206909581036779420532358337051599693819514811022494621899919580086292157242765545336412357384324559274387390714220283075995186610947185366694242289069961677942099114024701160393984327330261065615585807025637827865216696398055624734898676521235047909513607799208156553711210890864511746626927141575677383982181343432474312549850034119186664154686922890191452942701469627376738999952613103633173437741344976377270136431628313375723018215207176926696591473895289484111128325791876363250930659373805707203309798920647912107339810785565631934162864140270078173673338096122936993982984858723959003061772959969883853961303215309814409407674707851903406259515179438816460525340552170662599676965893522517136134474993003377643676419003766242215514023520428010315165562907270604915728617615512465606841457409566623993944899173277172161117282797756329341729941567605828342836883337747580889399360308129552918280593802777450358783491207319586796276779929640707361472773830429713455792800538759511334414193714740840911039196723946661120947557712346718692073098064942003822776819006059014194406785120145962881779579475420283564313533581960989635768743656538178565680171118731710078290101829988247665517492685251333495161286407993719303927895300502726990730059328227728724652451400942288875763619752172760863611825231872786315352728155853816586699005982669985220807403789557182740808913281625166992013213427888410515126999034298328719887010896572020188756173747970431362165073393345698297748481579131989001849354007799473153877517476091813672995933969100601815835032614335331532462652372431237082380550463155459308793804557610461790595408720092016906849702870478578998753737381424951444194952536932367188348849914019859077639476213084178244011627791510425108431831130458309985784087721776008563194494336731351554583378952997060697919212994883759368364337338977777385661293814192551248571984055588554850480558062842332960649081022733776136263314046874110974106711289360822075092507473941047753829817558158182469705023876969436565927418449467620172809224832821445939813535650921633184040230679214946348168730755447533404585560163569939607245932293220104512688810273851664926340160402332204129296285758700716944973876477032129656478317169965238568419803435180425474026550390359128244840513213902752960357062014684110834344061342805774119930850534223796453036614798351591995339876106083202124599166121571377584973389435947061687684585175462517327677296094309729397016942261280736418064977468283436498541749330833957556486322494967607985181321887482939011841059497893854800)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422939670229692228522350661201171248481403875691492669815313050123,75110144357079076757814538012160076333,37340443892466804992889,422945697718682639628789521648832130874874115334351285236354427884,422945697007496941189588296437905584274208900430060226085956004846,4576211408288328688,127827493537130696695003727861045399758224443488969833641059947875990736401407733122116596,105021344610109529284384611768929823733,34015270759910479945319593089028421722312468861574619941813903033923709943,422940876193427025596881836161217360369178434456424943194010463224,422940876193427025596881836161217360369161509494950338385564576761,422940876193427025596881836161217360438513956988782770250933775354,422940876193427025596881836161217360369183270159703401710709287931,3464731657776554193689656001832692616144359252668604549856329588288508,34683500108955326229501,34683752310534458977278,30256281531265033841663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 15618838041256295845125878159026544698416338109475740928874085041675315608231097785339961103177071363778694222558568980026952042735787007275996114568371605758202827400108015019410591631748295724265544363471667199061231192410394885145914818505649895390973001340020332969422581182279534878529968687744201571393370664387473947312804006454288620244786658806260283265756953446146209456657354665545345863300271621682070250052745942411227082243859718000863493940165299006848558800073320138467306379262326645724959245247196731182492658609760308319500900688490325339780587910472269027025367545632618600860099569365984424803724534570857049514549133786652692136731712551412228996791710894671959988806756925450506392259054708915432314461247370708965910326386361331541249826763250956522624172606960863961957785426932040289787114112390166471383775095733060872903410475602442028518289480216566145008592657988214890005574624777670006595739530472642622772759610610921956254644147813986440413456793470337665664585582568225023944489972554862565067957016575180355243805970678273468399473537868835699840841553034522754161750952999740959317377224588800894569558211729022535576892920888700157473476079362959130055812449476571308910330127621939433206186757546413511966814996069331558513431820655006363629982932384561535154966615536962714094684398711963215682651611823468321427453972855789161867193640691206680113406056847038334422441053176626268067665729450360601662540920952628536975257939688443028499142731000254715308277287658407308439092263820017440485620122670144867933873334231407740428770100871799440146418274282746168831613201460750570097010252404300007130108809806082647112533581207754013290831736623234111442379821420179417074942099704628615068606661516071430687393356573153404159872938694417152576400834470166796933968750077819827439838816576469783469578969301292601954177231127218270928453114162006050328925246510023262784801606581967070445667232010227586352623168863852043395779585774262358734130186494985301574558935080297451745749271056603820329217015034172938133959854819643211531429539058155315253379956807457334286047649603298999433079983757918313818954171922663185328158101268310554504541651650471668826207611182703103264817218406626674396102198892003143918968855212161267694660346247967700990165782747070523602525437115092516731471254561523805882183127440697508359399303159451608539353465385565322227608886437140056095396939452567879729651909237260033462572130571661464631214698020338769819106341743920726060686776953393006605624583796604136047648252453627856771391294355482484374240205286722499020988417775104750898004007914337592189675540376193874661634583844037217089180792535728474477455567258294879175042780652980074647958485893201647833923352821858857008761316838009549666776391032607226356961858903349553481819072941193616201774770138074507959972565495964161963915501710659904015369925496)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36749391376205698673665,33797732176031713471490,1911606725719918924455161408515,301058836402119036642307076,379611415068972046080715782,51628377713585477114577432201016407335194068432292304976784392,10385851606819492837555239128574985,10304612958345951031786379854621706,85080734054259980406329507454762232847,340173277405335086476722982995006513103466166637496729453442774457519027563536,696981374102783355931824569079836967971857,3763492480380958365525487561749,153552027870888401300794390,422939670229692228522350644849006172586621932280917370494148717629,3763488853161065929439658781852,7870416797987819178001300456385693,10304583293725074879822020492635331,10142274488417794773575698454850817,10304662544862787635142154567593219,85080734083981415483323042964798680344,28383081740502719641479728691036584002398822701803878607145055730452049209,51628377713585477114544760441250524029333030776154606030728511,1822460533715320677872888360256,1257883702847082989287178284362,305895129976414305964141899,84413848149140145748191436263905865038,104510035373382395821664052612957919237990045494614,34535655960184314309980,51628524925955447460556864765773603560685709059654570804161887,23192514651885887426481835989882960759269579745957795916881295974331787696636712889697,6302361055265801686321671591363460576847245105320621944164,51628377773451142030583895799011462415231738089341596590320997,232513542632646774995053366352405143171322964057804865240080603171971735367016,3050435381382128947448821460360,51628623005671524557487092191146529997591923123164938535087497,588077058089850242918679794960739932810635,3464762923568592079976552396256448989775854891220899701148721494797708,3464754694839841736152093232019880589644492673164493112079517530631568,422939670744652638082747318599123938155741510815816039525246217617,51628377773451142030583895799011462415231738089341596590321042,422945496459108248794452606537380353518651553027335736642829200788,51628377713585477114544758447408589750109154678217481978129900,85080896392775852466333774888106896880,10304583293725074771731227631070711,51629088884306812599585431358965594591128453687360604856921592,422942483254100864525529002888301990688537866006879619363475205625,422944692818431650387718142193251497075964834186197018799666277883,28383000809649264550325190523621089279054434791068623866352105688869023230,588047811666379304603933348369033654611455]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3230738574946139958800105661976250926971597951757779860197354743093623277090187904109280643652220022282394472924315912718020800657956433942600593273703590782656867326514792204917447153200540941674921160928197188522628049972546710948700226982997030865381492810962649452937071857504867280951778462330378660803330607138150509398746717742187681343711630858020899216847865172465560028491169590260326003232583999891967016980796713201572259302704630541348555528792110999944295306545245543932155693123374914490829001377214838154293111259236704171499723784721231735187782456624409219396042592299145361084616461928925992242707742218026524155330338431962339538448632918808205960381636581344338279299718222683247804260175705193410389383065181545673455631587316418953787093915555997843078678293442606860075513003553388881922505471624552774565782960254613583769944816146805287486876939132250291550195276692083126061839729937019774396642114831648372785096356795066625977540149550568111986370537769570739979414278228649163289906006322812014699726311074767240660916465086561527331769791543909808631226977234215111353466038694604663998537311972380101599300704939490874619594259777372574119777086562840371998801277452462625104874667616777249656396740532024065043120673496551089184508938821725304571937853777553633372234701490591145943388712121216307599373993343724729614697328748893859599514926350760804389771736298545140014773125882621608239174147891433500383326403479832111831804294001267574215707689794987743148701355388150157663936597193733926812637070508483775873410248357575771626897509560782346555396388578776695285501737003739737235622853148221272849230533720138769153846482141944316041108531370454490118981523993324106895440105108747818591561598195405191278990460263608224538176401712504904398347655557674785260654340376814581550648093397887985910809576784406432721799877905954681250920538005192919691646896114057272401502753276536493389380005338870928855662719553624979209265051803816178675324745728203999835559136746992701698111303170005258296476957191776179372735493111160614266498724992043061275923946269919206325203665213899191991781352740043868262280225856191308116929696846055279388805490338790070477763994179651384520438996839423116710251965800628574176417756388819717989766998597834220988433784516968769376136869010340755886638235108077765765531406070527994311385632926473934443887608708176556345862922750601291983570443238699106632345034267052431835977198074910226565495525738541420300102025263572641776335549451124642913400839046432237603149969586185136163609614523997902163257229491437552796114186946179387770458411845121203937170595664767894881538210099965153839717049868255483555846744367495965643597650341713806233312965624050385314975239594547875530221935940369012338577460756027427184762163642680485973801298037244494878694271340471901078816055372564650618653820440788110352829999532392087681205936939057170236125211564858505267034214847730418033057246494499336586993777881226545695981179096533426461629689124200792188866743107196069683508212301570558155225985174522645191124257223041688413066428660866954)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [71783180135056067456534819369097539072,515094554819251076671619898896900785536458327427987416947817065986,696981374102783342633197795423546388786691,253228319048638126180440218127293558280,232515751771192303770083412711602571420850871859802288146347876374915967266313,51628377713585477114544758447408342176610769305339826720386610,51628377713585477114544758447408352080131083588382025913380749,422944692818431650386826074271690199067830928391297207867861806990,51628990831541923248567201107753133266385960116349125250166673,422943688334941618182628568361801829790587479646921288695676317586,1904778086202250097731396040710162428571278762911288551947829215609151981306163096,20851555129871551927647895844171677,297423793991242603572080542,2446464529916591988832194572191,1328608593064991703390450815850543376510880,28383000844207672616348284268441631117933296710832691386242687188556230561,35273525723131891068834,422939670720111754783658575012980346299747824033273484052184608677,81091670744159159619976816494625861545,6302292201365414686840723910187465912895065121288804020139,422945697007496941189588296437905584244503177108950941670869217197,34075567362503164062262327970934730,2912746414644901039398085667063613186036141822848447613219920770743747491933368269,3464757985848956384550488293078003490110512010419422685879675072720847,422945697007496941189588296437905584165260505122983426752758165502,4238857826918198131516541153279]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 35085644558266718172566830767572038071377602416288117979771002164897715750243403068251544851138406220784171846833211682033489592712905460087422397992742242200308487370515167486068433668543254377732685385205081345984846110795190778669796971934898627719412639591693908000777636723071388832794847043525111170394503091131640088789473301851094745961481684021861533828040580069191960843806339763438676996868282596002332307608714774321094914901427129769105072900462090014579618707139212833816325791153528917981073917887863869016343380842610404492564482907962429707029333875246316720607809606124591502204891667693612340725380501560828525104130652331214936147341909761862916769466346361897934500749380326088806372991548759006282076976366311620594922526019390361969076588012812092915530247140927904973848728811845642333548771488088363105621198436688472637009144522864352880923397370275592735289032043193345083289616757933617893271575180871892981567710768197096819054380612929177625473883351281466497641023390616105243329449153354061541559918508645817885716957814909592461940202648684757224335079729893153833209011221877110825873464157032042076657489504280103277184045196380867213909195723004532808131406727717149526629494803240490221184481096610780100293162163332163094279004156614091762217202604634840322372620931786604768769005254116713263217612912315018536107459743212282056919314193882240238414117284051206037337326409279038743846493456605312260677650070865931531109125062532192552858712687056883672926145219286460916177519454430578319085781741167739854886701141333407303780179365568600637827336299199800942551084444092168657809683402296629178429905866765171270600924276543662450937281924159932572428562095468561325211561586587149039339378185397665573769738624814418245254872775995570741071388668393334676722340624506949449832650560724255286512063663058774105830595544464541001589328383782309742854427320661874796226083573796953976634230837566094033348246148354747439087274683957584554147558942240818702538823028226437422949661553366065169308954393816328745955284325071996830478277657562433348754642790955043212026897939517425109840963195671814339712585893539547966561085694309045470497672495006897267291043975754934718596483282191288487029394501210708435976488833591727807136439233151052609589852128188352353623243075739108546529497099496251191063829976465236817509544379625916240008213453422325442559267501942937741329683068052322186351819185445130103534362169950298590719504448472930558448718488623549728394405663722557614501696647938804789548734416551453954393828036263167133302037034553465620402447158672486117995879643287901258340983748166554970746567758751517944593031076613031221907919035495001491143002663546212335491984437801792282667655855575473547247770536422511859745280002419005593882701827544068600827067045664345612235448950848348786856586227139843100647512807310448)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5621571819771138089416594996288442001625931234031990333741388895531097,310731423892980920827293787,28383405301005160196308219001710071542121961806166344322492469995482558563,17850659869133548515177047356354668,167496845590928366066910446216868704370,51628377713585477114544756453241800220508118670542158133211251,2060180081139954184440602865831,422939670720111754783658640351847579912721063139300736994272260264,51628377713585477114544756453241691262436240524941505241821353,2109704938332592719011907383466,422939670769151612091367018480447451148730125541573602867703885995,3464731657776210893733856808206567937263371180349564533379047143944364,6302367041576195945153625051869892073028707590773579100544,3464767863898741826863821329918823348956778556753345965571187859173770,28383000821169202669490913748009786993671492399853858273626159853042315661,28383000809649264525763350385350429522013472922699436910461794520591544726,3464721778521638736059481567519560650265045418818216498925489289081239,2287990063768978781201242534296,275661653156300639505396206,51628377713585477114544757782794324462602732584174573627322863,28383000809649264550325190523621045720916977820724980896059448774821851636,422945496140241409546688553069155713598515317125289294337616032245,310731423965091317998465526,422942684243974002754145921218148381864811902224941971115597017591,51628377761482540282327797459946289857878076589319453626774008,299847992139194518105272825,304684285785505571028775418,422945897997444907206356458248469945087323887706775091840393064955,2495973667679122206547114373628,232516855969714778990323940711869887410766106461573792013300169950516825469437,232516856225842506078000106081331873587990680218240501082905623288914602537470,422942684243982982220205682285677825304424111067814737165141062143]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 140920001282499998809732399080469002077699676748440102477341941757124341558869265289740209811322261696368180332771841112882868377134680771714370350745985330380156410263084429834435367091323653722540046019145679058657058100267537005730399824396854316064421788169925599879546232879031787891085268681472939495048846701904375754736069277621064656518110141564554396522889366519494125092252244115874635988327804878214246322560358490406364369577870777845590009564815992008747985854167729444150290874771011011539918888078754903508493155540047397289847930670276710294600011788647621151479982633699899210739842853404381975434305763079647500630677735455070261373512419622921096936520604942776730947624439743859031813606070887172124050267734823025340670088829241760562981331786457492975349283840114894930291748986808420485201895324521899659669644139463664389796538482309068542955181894046757538215295079188961989853531571341929750240050549721616873758595073286166993830222916287436871162062947654383528461501074984804465702140404003184095499229545546699621815032331782450174079734382425153214446564076194571117669917006046281962568209308818119727174570833481841700734820108184341907649035015547725880572983903427516805495041417484175021153123926523607330651106051476834434535862585592846865065205643807871731739959434985257312308444781626090842974615061147569319785599018984731322183058099870303800712965601507237871763302107805101998763127363685800199276639344138996886548923743325906649474641319058006411507258678331442059334026087222809540050649694176005742383909845856916915048951402195851534879993478960439112396905664804888037687846608141337155755002827091865719287260695971748108616278154243425314927232390118903153648459396644993328749972273326885241600247372511373579995418108041145307162843734159587106497142672438609981820859712066607213883157930167212797142768076533495896956718640174994463440920309556290549202695494129563000539997538850073747945730095953231052605746492496414099219839152969574707131456577299646711285122932932544076152408675357179552542069341341488199730938575226363554314291308950670792020233344445879747715228224141449191239486282647800496219033499747522836914750228297492334444690800349661607806155456736209042277004393840430645592519448288805458646111156866516113980198716533138405530444715645810032666274251986501805746491656604814604899575473575817998864359740456085427375856129160876718163427632575165541945314056588171432435122117056575214735513792610090093599370524102391524335908727347727234802973577072105264207106833616258240753513118452409094340599194953001923094428351151648272452154930146044126364079739882614707914433372409724724108309026431205382719211551581073265029390663639478236455795046128440818773135651567084666598303224314368123897963142460744740937861768851124587604015839772395626972412932574135340184319825144886105092477638501458245905113867690274892427447085072309806447341138430560357021676356548193836868590563907600)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [422942684317542768181768347486878482607638951881514215029953966596,3464757985848956384550488293078003490921838105126432351964162703143456,232514205685637643504234124554600003725065244136001868375204930215991404049048,275660765694750343681979033,28383081740501313497119242760774308440586308788815134169928673499337372327,51629088884314120419998861513221921909646125192685032832414376,25680462072491843957418,49820793185950045498406238728193544294253886742899843072799407,51629088884306812599585439335388294262454229756803961836712624,422939670229698215929807910008704285009312148286996586756513903284,232516745460875289789696369176657486834558110003603497897801493461766535295673,232516745460875289789696369176657486801883692025216588368016560209485245100731,3464721778521638736055096571958503806046596403453613020844313428144860,3464721779927881185240590057130104940114616947362218188367338384306913,769322778486989097513925410023453883729405352584065842,295011698492808666714125107,1263254437762058349035416018315208904061754,6302292201365414686837400840198016921396821364559024927548,6302292201365414686834076715404412998056303295260941267776,51628549445876427985129593668319923315860531207169001236378435,3464767858876300299813023237559208089990969650102291707214893646525252,3464721782539596874858146281483829605379679507947534497750450026492741,769331914254906731586135870587162237088382601995400007,232516193442515286351228715193109129387365170493995172425778870439473468322634,232516193590785113766156736842798611549459444217406484392296707098506069193547,769322778486989097513925380260906768769047926022288244,28383391793059254243019057735363295168201329902782192872785878447124034423,2179035628555854973919549993848,51628377713585477114544756453323137867910535932750150728332153,422939670229692228522350644847012006074390900044834876747707888506,19959802654301111958844889001014139,6302361055265489437775272089556973958730304556800255898494,6302379014197608959910330976436198376416050088899343987583,6302367041576195945153625051850048764625553067499951928192,6302292201365637710628921284615490094510662687974250427265,28383351376178125124868010291086082942632569290564473799488746068752380802,310731128745075742011339651,422940675326108631844977293149224369917806891536348395260807132036,232514205618186760168400836696263536213150435542502736611696481893829794247557,6302292201365414686834076715097348249756040609974209852295,51628377713585477114544756450077476862001484676917523632665482,3464721778521638736055096482603058566073154286754190406083442621461388,422939670229692228522350644848341234070184284006862676164986975117,447628867969081628943266162412049414832166156937046695536530699150,51628377713585477114544756451213529549582008779020835425792911,516740059376572282713774868079458136041442273105028470761025516432,63078620529366733729708846201105729497246223546588995336975249,422939670229692228522350644849006172616351841644798633554302382994,51628377713585477114544756451213450302071073482551182186034067,28383000809649264525763350384815140847879592520448493038249743890080773012,422939670229692228522350644839035583255879749825324156105996022677,28383000809649264525763350385439588936029831894359709993929322815256572822,2297839181092961383601331024792,232515751609368441254689222081576686228736171000364801643671761235144930145181,232515972734920124250399109471322287939763682799380646614575242779778040116126,46494315646707649100381122730972089319840258224849069085609497042833159073,28485069869609223140258,3464767858876300299813023237559208089341625501006728563643452511663051,422941077060619698054181631330876811546037943477769360949287760869,3464731657776039245253813768893366932057968943978362693212920874447848,422939670229692228522350644839034690453516162768672431559349416944,28383054780554646346479447727759374882468861762702224472072177954417718267,3464767863697874628203957019042202608176989889148018614616075502269436,232516635032900829643311401878200587615336965794520337455272022428033980740607]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6072095576326494798998583915726927693567180841612582240012581891945360195986093914802564956128092144904244116654681043954593166222882112401730599201342277781549485673190089781119029803122409448434620620960204394989667986202655532665211383052653199650762711607967600472639513227023279018562837909531743620610989276698046485012833604587115100571352008000201810409658768747163006010798913424857087561770828132542979668971169993061985031819496233479735895789996264407224969371412894369300739814131056801408295547904361926481359791060907735182993649506848597237163066677531267050666125259840584646067663831548047594852256508689031303476152189768152796401979098612129723899613599413734988129125026010211821180546485161985335699787147184793804013639375440236756320358447153968676988783083567477793856403544394425445148211734168668416906372648392208365262902621359196577309648349119042231278392162138352876541063225782074251511450107261236429959607700085751689008823275605939680253673858091870941941915110873179137718520489489311631546877325886201442584355492917937515000474586748448269837545870475119404566976726799306024375901196172546742961928007880741219835307955329967578770251819209083696647752887614758214495949746731581700043525207001146893269481888984737508582248488334556683913764293287871067004089449826326216406403658751553187495361686724911969860810414854658025787860982399927057188360937802306333856289897106182074658281541052483791264087741968850597611365730240623532677630377507862516820001569533320187356981363858567370419418422703055113913127335346606532834256286368877960263799033529682031790713135529027893791332566589645375871998481814549553747635996353485337326021886269497599859760575687769696058108276598805503294617800554113667584240617490671468327357184644844662131866555868669816644579955391212223457171428371736454918037131715416814771129727055440997077955707543898217737441176904086533391696356303914166228546447015188851739330985760056495654495423167159959642846421270796421310975797454673371594237956025961063768566208996665098881932575557252097459750778843795380232919645398481957178987553911235611540302728155770527148511790876852181427433469435422189280215231949136810445485494309607483019257740892081209445593031234457819253214786388900413565613805250838976820047950052924121048077782676032438441325330049033562254101359341245790840506073864336813695137230545269278548049121606335073928457537329527364921252945286114877973520777816297083308268859346232530576007001464226613334231991320008106291564550202125891547111895514016411288802872884674373772644191065363772357748882740994341378395696140147471050800511064349860676682237313663855729552404276535374696415515051043504739625133151643554489769547762050684787627087413082413834088253352477623570613603024889559469937604615432833021126380949324221188896246817428511354422204936607360080936897145419233241148579296276681932564094611813670754667293615444205231422480928889616915586922648492621110942657308333491266189828952533601800410912394993832767622685323600875325981151531651738456697522632610650755445100048846320302264312667389934884832765183674609641626133054840371985431775701592199401786015139678689516117212970)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93911471983275036317617844270130220797002920670677]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 470 s18 13312 (Replay.Compact.unpack 470 13312 18379263227251199825041781127169223666313257655320164330574228734935972992045400796534281622689318197873661199868450175352076702239679493539218744251359411923685559492431375994928948728178768875985849768920522920291600684030024650929633406996116487510134027388918906526035113203451519343240658299648574352750812311618743764597093620140017882237491039326441625744443371958302612549587671005482540006453998908862817413122107210922739923118926252335874776681108816524995500551834564099325474918420683893858176063444960022924240684812515276264558404037603756414369082235572786549827448413182622440399269781381879882777147196782185109000838078968882232071328168023106197328837098479009740039110647183259003432641637916636846503902958213765796572523280396947308672071471488541874389348012572336981860206981055917516758399933252047183785743878214610773138438010336460222480362292101652936527501982076774114157808707267727867435930833619130483637501028721863186946977178312361253527406749857712518687815183676386013627805392115195124989565431417384590488079143259307713513919952031218600168714697463334860904913662812720788851651298294790362785662919792656808635462804051970612619402703963462114282351733574332918443857685349337374311716753888315171118343341208781916739424368699019812545056935593843361414074099408561925350724209870088827286216137023810528235123498571479263694296775456814215252158468096664656177351955581038451922848593892028177394577357036734496918208007680370604849050292885745986448313272540769794014484039429126204919882814828851167300654142928987221197493062737001989790764117301379675946161747657501555693780274099310336007925285839953907472318005308764331198752236606660612051883646823415767126038526094528642176234758546651111058182565121705021791124732025582613929883234204861381948225793822739337311027526424974681974181395077792300593218834081393986288965291127292784764718185092975209030013771808203895840574641653402702087578468161149418512465861757530226959619122653650773095886451906081711298343129391703525597656654635685706997417584212353104284289841810141387446163806990943329537817554780808746631124637802060272066396303585232199202519500209969103625205910328890941654987674090458803060644531445683503692264894491482345594551114277156042674351883634093416162562948395195468421942020768888000398005894122363038383819090962961638139504286930214842643813039978663564753589843520458991634272781112797516028148875483330161725992292802130423983834122300887546967592606797224681211272995439217434828708295624456053032727912882987521636982010949847407833188788202045431385370116033364623591460595960090541021399125148905563802838586466042912847875650)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526957153710138718484788465774714965642347045594536792293376 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13781
  rw [show get s19 13781 = 231584178501592337526957153710138718484788465774714965642347045594536792293376 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have bit11 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337526957153710138718484788465774714965642347045594536792293376 : Nat).testBit i → i=45 ∨ i=53 ∨ i=59 ∨ i=97 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526957153710138718484788465774714965642347045594536792293376 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526957153710138718484788465774714965642347045594536792293376 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526957153710138718484788465774714965642347045594536792293376 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=97 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
