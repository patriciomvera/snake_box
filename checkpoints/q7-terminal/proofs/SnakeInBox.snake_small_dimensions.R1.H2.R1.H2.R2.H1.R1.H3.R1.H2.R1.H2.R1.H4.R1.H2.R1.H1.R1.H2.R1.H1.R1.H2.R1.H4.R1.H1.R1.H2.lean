import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541129293829)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 84122371432581))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 41232558546947))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 112711552835717))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697043081) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 1204243))))) (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (.fork (leaf 1220629) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46731190509573) (leaf 83418980840614172431630340)) (.fork (leaf 117108257235091) (leaf 117108257235077))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957683957892) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (leaf 32437539397651))) (.fork (.fork (leaf 50031738724379) (leaf 50031738740763)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 51129505521691) (leaf 51131384569883)))) (.fork (.fork (.fork (leaf 51129237020685) (leaf 51131384569869)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 122606352326807))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749213))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 1335331))))) (.fork (.fork (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 54428443107331))) (.fork (.fork (leaf 91820295217283) (leaf 98417364983939)) (.fork (leaf 94019452690563) (leaf 98417767637123)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 95119098552483) (leaf 125905424130211))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692565667) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125905692565637) (leaf 6641602578041397330052)) (.fork (leaf 8412526037914533249156) (leaf 1368103)))) (.fork (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 96218610196643) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (leaf 127005338427555) (leaf 6715398561535624495238)) (.fork (leaf 8486322021408760414342) (leaf 1384489))) (.fork (.fork (leaf 22542605918217) (leaf 57727649128487)) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)) (.fork (leaf 1400875) (leaf 32438747504683))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 59926672416811) (leaf 59926403964965))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 103915460059277)) (.fork (leaf 130303739125901) (leaf 103915728511141))) (.fork (.fork (leaf 103915460010125) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967)))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 91277957943850287122169894)) (.fork (leaf 97318524510375) (leaf 105015240155307))) (.fork (.fork (leaf 131403519221931) (leaf 131403519221927)) (.fork (leaf 131404458762415) (leaf 105015105904807))))) (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 131404458746023)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 97318524526761) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849681) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))))) (.fork (.fork (.fork (.fork (leaf 63225610002451) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 7084382990303170461848)) (.fork (leaf 9150449853405433594024) (leaf 1531963))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124557991190806554) (.fork (leaf 103916399583387) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570745373))) (.fork (.fork (leaf 139100906021037) (leaf 7084401006900703232156)) (.fork (leaf 9298023808194401697948) (leaf 9298023808193998979228)))) (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588483047582)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 42336097181701)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128106595147913))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (leaf 112713566560397)))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 1712209))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 123709085524113)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855378520966094717072)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 117112149942421) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1794139) (leaf 52233044189259))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332555702301))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 9298154428528259072156))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195679) (leaf 123710025162911)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018385) (leaf 53332690018337))))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113)))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345474257) (leaf 141302345441489))) (.fork (.fork (leaf 8302034753247350751392) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 133606435217571))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))))) (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768))))) (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (.fork (leaf 67627415068747) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 139104127639781))))) (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826572574827))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 112434676557187076642734132))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956300009) (leaf 141303956283625)) (.fork (leaf 141303956185273) (leaf 9187586568371679461560))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)))) (.fork (.fork (.fork (leaf 141304224719069) (leaf 141304224653533)) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 69827243663455) (leaf 115457138711704186634747998))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358887647) (leaf 141304358887615)))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304359002353) (leaf 141304359002337))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849)))) (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))))) (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3244303) (leaf 3457297)) (.fork (leaf 3277077) (leaf 3211543))) (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3424537))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277083) (.fork (leaf 3391773) (leaf 3359007))) (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3375401)))) (.fork (.fork (.fork (leaf 3424553) (leaf 3522857)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3522861))))) (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3490125)) (.fork (leaf 3277139) (leaf 3391829))))) (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3178841)) (.fork (leaf 3211609) (leaf 3391835))) (.fork (.fork (leaf 3539291) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3424613) (leaf 3457381))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309933) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3375473)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3424627) (leaf 3277173)) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 10200743943)))) (.fork (.fork (.fork (leaf 10201653272) (leaf 11543830572)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 12483354682) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16644104312))))) (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10200743947) (leaf 11543863340))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12483387450)))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 98965710602256))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9664323600) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 98966650126366) (leaf 98967589650476)) (.fork (leaf 102266124582956) (leaf 125355869110316))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 98967723868206) (leaf 116559910174766)) (.fork (leaf 125356003328046) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 102266661453876)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12482895930))) (.fork (.fork (leaf 116560715481146) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026)))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 16107044943) (leaf 16107823216))) (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 136353669906516))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.upC 13 0 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩,⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),(m.bitC 44 1 (by decide))⟩⟩,⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 57 3 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,46181904453643,81366276542476,81369497767949,327691245096974,362875617185807,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,59379802542107,340888606314524,464034445496349,393666775060510,464035519238175,94567933251617,94568470122530,217713772433443,367281180872740,393669459939365,376077810765862,393671070552103,499224186818600,62015180842,62015639595,62013018156,178140481753134,195734815412271,230921334984752,195732665831473,230917037920306,459649822396467,442056560644149,512426378563638,398961164933269543421546552,58794086457,63089053754,55033827387,63089512508,63086891069,34536232497912903700543,178141555494976,204530908565569,239715280654402,239714206650435,239718501879876,239714204815429,459650896138310,486040249208903,486039175204936,450852653797449,521227842523210,486039173369931,521223545458764,21745864782,25503961168,29798928466,21206896724,408630210234900743977504853,208931102888022,195736424386647,208930563919960,472846644777049,208932176760922,204533591281755,208931637792860,486042931925085,490440978436190,481642737930335,552013629591648,244119770468449,230925091967074,244119231500387,525629111111780,512434432610405,525628574109798,543222907768935,525628572143720,543220758188137,244120844341354,239722258862187,270509660278892,244120305373293,525630184984686,521231599505519,525629647851632,552019000922225,525629646016626,516831405510771,31947657332,33021399157,31409672310,31408623735,33021464696,31946543226,31945494651,33020809340,33020285053,33019236478,66311590016,65774129281,65773604994,65772556419,67385397380,66311000197,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,302267762492004626020765838,274910391472271,266113224183952,266113223659665,274909317206162,274909316681875,257312835670164,556419732115605,547622564827286,547622564302999,556418657849496,556418657325209,538822176313498,279308438048923,266113761120412,266113760596125,266113759547550,279307900653727,279307900129440,279307899080865,261711418069154,261707123101859,560817778692260,547623101763749,547623101239462,560817241297063,560817240772776,279309511921833,274910928015530,274910927491243,274910926442668,279308974526637,279308974002350,279308972953775,270508584964272,270504289996977,560818852565170,556420268658867,556420268134580,556420267086005,560818315169974,560818314645687,560818313597112,552017925607609,552013630640314,30507002302834934255472677865918653,379611858025047785011482815,25962752060549764298607203038761152,25962752060549764298613802255945922,25962752060549764190503218990452932,3723878398533908715133967536326,35421856170492501987528,35421892403824187412683,374784418815867902207693006,295012731564574974149791952,196734912055399041382967610202922291410,25962752079892577412441269565657300,27451673835331179581655,30506011840789485172599468301488344,25962752021863695240977312612389081,311907879299243541086212315,23909610725211147210972,2416152798,4026765536,6174249185,10469216482,36780085476,38390698214,40538181864,44833149162,3490025708,4026896622,7248122096,11543089394,37853958388,38390829302,41612054776,45907022074,129757137703163,120959970414844,120959969890557,411265404080382,411265403556095,391706724319651455163306240,33650680691584670011649,31289353326164871090434,33650536567599693697283,394124871286943072905269508,33945864629959086248197,472847183614214,481643276636423,468448598135048,481643813507337,472846644646154,481642737668363,508035851194636,516831944216845,503637265715470,516832481087759,508035312226576,516831405248785,25962752060549764298607203038761234,2525699939344351588937154498835,2357267556681259372349974155540,2525699946428766109927489310999,110874169624,86178107673,37635807919851809476891,379619974628471217820340509,2079965361398734984301899256095,3109892780192054758674024436000,111947911458,102821105955,110876397860,1399406601705811616492400286812954677154089,20203726429766389912307142815322415,29856974723800339790458176694391088,461828554846805744978694450,461828554846755158853521716,473913975381508598435877173,494455678061052546466844983,23041778044314926414897535674814777,3723878398829110705291095970106,2367220645020199975997378335035,295012731600610359648588093,2060145022143449308805405741374,2476152119350389026210031046976,116243075393,301056917940763964056211779,291385511383846930658562373,36750364204313750999367,461828554846805749273661769,295010370147117758516138315,278084965896596592349352269,2228553225847193157073919119695,3268312835528038054057002471761,291386101679666085457367379,20203726420095426365493659035701591,126291426936989628764777006963582243162,102823137628,84567363934,116242747744,102286266721,113023684962,102284235107,110874038628,101210362213,308311653576219430940381544,1709784646780773366659653855012440492937578,102284431723,3773395991840173693419877044588,696981374102783336584288512231770890441069,113021522286,110337495407,696979375635865440794415236090395668844913,1862087914042038434918423728499,478750269027835068952154484,484784271504135513069195638,3723878398533872666537954611575,3819501137640591737,3070237586602510439716137668986,101211738492,696981373615926277934134157719443315626366,2198811231504886504404969623935,3783299521305122794240196153729,67797605706495997883648211980384342408,604411275099286884482646306721391148405129,3070244840157428127491185906058,24015571433298488652639064568369547,696982703330561207784734676854433046139278,302266581756288517379789199,3723877189608053071708579172753,461828407236833154376339860,3763492480381354750471275680151,10304702164991478401066422056653208,111948763545,10304702166201142054406405964435871,111950074272,206039913258080851337445417963576201635,3783299521305122734857978089892,4169529558678970041954773569959,102820975017,3080149578991026791500423827882,116242289067,284125610047548079492993453,3723878399419406515654096589230,1881880445346907620353327534511,101211345328,1733320387077744279796490441138,297430878405763610013012403,25962752021863695295038104622502324,10304078169458791172989369094705589,1733320387077744297390018793910,696981374102783336584288512231770889916856,696981373615767788967665741560503438676411,302266581756288516842918332,37192960000856571285951,37488324078818037895620,3783298311641415384671943856581,555392668548685884668290331002590109766087,36602664210315653419465,25475914766626949163754738743677387,101212262860,25151386309447765522154602164425166,29856974740725743986936139547644367,30830530399284500837764638853992912,25151356598886822673028006196384209,308312391481982579375968722,86177976787,3773395991840173693417729036756,70456386216624323759461067773664432600,30506011840789780536712606355067353,111946928602,86177124827,115170382300,461828554846790351815905758,24177890131257704209623073411109344,3783298311641415349487571767777,30992789678531565930457468298039779,30830530399284500837729454481379812,116242420197,479948568225676996370371047,4288379048182891887777912721896,3733781910583041524623105069545,101210690026,479958604479581744309408236,400169500385016218778800621,70457359891139638563532955323616924144,110873776625,268405146651463656569278963,14006076773995675188055228005373995211708666356,4139826251733796487500073275893,3733781910583005487027845075446,3733781919438559667073520112120,25475914766627096899847914417197561,696982703574227489305465605738508566008314,3783299521304960605271392489979,25151356598886822673028008880935420,114097164797,2276058375216236191106173731294324200706559]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5130918926423793301465001091389681969951570001910595429755197603933836649021015430652483746548974223357237016545185018569443994097977357771032057678014462587489544382264704755379851106226152027909909569507864785357028050966935796756478698582199898807290681675292078418669607222226646947772316364560173703149864609923240342140267417114220397094414535860111838670444401465576300352260048657232463692506846428928603242834726583885872910489021302544422654541761031475756520545144377982354875633624950111406789648801455285517085197076503232768285983454282318167074382742289242998221058135236222490042735796650408943586391066672745786956868244436343220219009341609797965362287020806991831222955104533194070895127190987768768948626920682191273919895228689173048854656906023761018729727823919153132514177691326618776381675102133187476766941439502005710532814646216883362599972465910798216717805885058124821845560903201590857954079111193286723918807114971505937761554336886536950425891183097989558812084602666809458803371034181144784227289794581478519830665627231596360198747358088284613148295381816754763998943567921590824222674649956288572577538901156716181078683042837855127301155149110406657952573333988879976674145153835511764398420246895481148602701696578439742826294480306905211788365079168536819836948831543652999757901629437198861648960773204888405442842695841611152126338787670568502591664607320623438901548529053177562024291693095795992602087221349829816359965312599699965093074595431893414236959283248750745622525091114153144078146988288624803662939659632493615433060828325322322223994833292570199437907523048493189213391284359348440734625581417738884509286229210696012992373824621703278971393326053847578836871892131932045745130276023296808364047897964459240713691047465301216341262131820730324705437710794105222286199446968119206330038638183952964001944896222851098198252945114781440969577024470635326091136561992838054268846533068284184811826472073226682406219204428214539549082156497869474975239266323615485244285146505161469025846206273827496363048182877511885479228667329973843089290596387031512633198432878389331323552198301636736186112094133232048906916724792833171046933524748281155720923401614532783230310994608154475876361864727240688218932137772750326806822883070193418653771535580083852539293730701070864724247444512281544496243111035359557166057045370233129038577752009274420193908424847596807371895150872767418016229827118846079005171887829582934521249670652735157373816900331121873398757380374116790771782353761100972623410524340070603125212637655117527738767045063019878302637333908403961324094635404035409768298438600476303435376973379158021955563402779426228338410128914503485984152340566611265097103914150958311055194817763809577545783317419267581719730906395582578451964057369378292621770054961882943518531484481254670485972022757352503466610820180518424451270739727469361321543904163819043413519454464799671859187349349743545179554261534403606081938331480117425484704637940351436433863789875248400421290714529502790423887146385565001289007990215488182983489006586811396988174827819105369329467967877675345554515029201498815048502154068528578624685272008115677246962853131833841542213929289243632547824725144077764354552906113487258930387573355630951785592885893971753443879912235946011585569794772597819495640362928459061343775036080975647512950296634026047645592712871493852961183681381301679657406569738493927415261580917757558701616647939177725365498186587588927783711079260543856454355523410285740261762665042333136070936882108062438715007218356888798940796322065234017601678748925236345175845876317911508232317291099980615161099816766737160364278551679477740211128541308972435012326587627529893660998716321025717158667860546337337688954332093476692122621832941989325290113856564433271539860878956054561541113885381298677766448697687178706821263221874500578236481224825554708328318863366163299790719324087906547717556797456801106963299924197972552942829758688994814250177784382585656013081321277255161721876349242257637914557962930490571912107252189816126102838446581234648404116894512971471380494462979151454540988771894869924979687391223645571417931193295880220090532261143103378381143557922226845776614661898334452483963500555467323009253218365134065281618619155784113333118636851478330710710812674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696978715322273227601225813210044405649925,3723877189608053071699988222473,287750321236769538634387979,3723878398533908723922275439117,3723878398533908688737902826000,25151356598886822673028008880935441,25151356598887265412911171535933970,268405146651490075718423059,116242878996,28558900523671824005096054492926486,3763492480676610742045980365335,30992789678531565786230128157102618,30992789678531565497999752004866587,25475914766627096899847910121706013,85080734083956028483959120700346536482,3367345621852282965716307153443,253892933046530587658666959617190629924,102821302821,2080014525801965732134944946546010033033767,3763492480381408725488492253736,30507002302834934255441878655406633,25962752021863695313034906650448434,3763492480381300654491941311028,30506011840789780536712618435154485,111947452982,3179160593728676871368181158456,113021063737,3763492480381408776077034000955,374776154674522877107835453,3070166259093691429063660081726,67798417171261757632956485501488140867,127895220370994013727906730510039206600894300590662,3179141250915274771736566305351,3723878398533818651929728488010,114094019147,4080405121582948001594859852364,113020539469,110873252430,461828554846790343225610832,3070233959825105641224507953745,696967412583903376551116235834102146798163,3723878399419406482655862362708,29856974723800044570495402229895765,3723878398533908730519345533526,30506011840787714231125196656087639,3080149569840360739476367479384,25962752021863695313052503131984473,3070273863969513885511768937051,305895129976429694563029597,163514598081719703039442596497687450208,34831632655246777520738,3624823851101936661010415194724,297428516934256594264887927,696981374102783355927101626065837685215865,83086648750900355681845256572353122939,374784271350003903954096765,9612955464063916838501131592525276676139279777032563298952,3723878399124258614864468775563,3783299521305122770042350178956,70456386216624325530816945786311742096,32470161148251430589078,99063206551,454574999821002989960434330,379620269776376397172642460,3783299521304906568672933286559,26043881735241000870702729293337254,85080896283817780883480220993607144103,84415795418924466409405199440967668393,304674690433802035743036074,116241961643,295011108088938300936131256,127895220419994674564521869248765150071068923040441,35420667275173707649723,5709671415984737790900041143976249049563828928,696981373615926245292694270235690526577345,4540129834176254659,23909772878986988360388,32321614270791040504518,25962752021863695295038104890938055,37191986873674107359945,3763492480381300700669818606282,24339961183164980600127593654915787,25962752079892577412450068075025100,3763492480676610709047746138829,37486702611429177889487,470287197922664710911759057,459410703171527897864082131,295012731564574974148907733,25962752021863695313052498836493014,25962752021863695295038104085500631,22717170333583424789525594193957592,696982703330719667736835830295285886096089,680637185043761743939122031412482794525402,30506011840789780536690616122512091,3723878398533872701722326700764,696981374021653709050014098948264025002717,25962752094399687247816819125555935,374785156793719442012574433,468280382616925646485327670351186534470371,2515784337298990773604500247269,2377097571032919189162559148774,301058983453607876630287079,308312538371295651678524136,278084522940494462989243113,2387030109256473998780303807210,2466258271770738336373847757547,165508926833421732786123997645828133612,2278072040624450910164612682477,391706724409732243803738862,2466254643222374047011697201904,3763492480381408751883483222770,3644650234838908650420291539700,85080734133499024581226028607584113407,30108185147923100734208,32173968282603196322561,32174472685761461818114,26861594246142497985283,27451890065298370401028,34535655962384952005381,30107896891158669955846,31584104822205691007751,33945288085635041661704,360275537912893099765469961,340930363831959589640278794,442485446296811935570006795,360275538129070279925764876,442483380261475680100225805,336094069753274360757031694,423142632894712303955415823,423138205676134613663027984,20203726411630140840278752526734098,272040779628476411782599443,253902021312832249476518676,1238086331854510674207962862357,1257898213499540007081870234390,3070237586602564485112031548183,1257898213499503969488221246232,30506011840789485046408510727557913,3783298311641415378067089462042,3723878398533908730530352501531,3109856503562975099229216084764,35049271596843900279592537636475677,67796956609947007405797159546214552350,493256788495342665231176479,493257378863210619048629024,483583611051007752809288481,4278468278593876283036271448866,3961558050225831309006515868451,115168219940,4248692427096181505826641580838,4248740792394188442878695838504,4129915473879630650048376541994,105504936747,475112864947218479671546669,475123491568991181428036399,106578023216,106579530545,107654648626,484794307758040261008233268,484794898125908214825685814,108727866167,489630601404366731524510521,109799248698,109799904059,282920816586820938068792124,282920816586820935921308477,282920816586820932163212094,282920816586820940216275775,282920816586820934310695744,282920816586820934847566657,282920816586820942363759426,2317687329479237166440948110147,2317687330660261145925316645700,2515777080644479539525304587077,2317687329479345266027755344710,34536232493508411921223,2317694585100622549241644585800,2377127796244516948732844577609,2456355958758781286328536011594,2317687329479237162042901533515,30255578934535570723660,34682797512225863111501,4863988760683451216,20284796639806441709950702827737940,423138205676125801732084565,170826001184781784651494540172781556568,10385851577797746913249660234961754,9817716331555491812103613364081501,276876482852898319552910174,278084522940494471847613279,295012731618624756815860576,3723878398533530386369204687713,3179184781247963065413590029155,3070237586602510439716138193764,3070237586602564485112032072549,285340734711818994744169318,93181881081058901749324779886266653681301453411177,388084079742198385351594858,2476148492572930182314990343019,2525695107773648276458404778860,2387034944959824514898825188206,2317670402009005334650303419247,26043881732822558899625518589285232,459424427603199320989242225,30831778316589461103425851427263348,388083340809480362934342518,2228560484715800079741590737783,85080734133505068915752721102109676410,155537688445777277236280410644284052348,295011698492852656843920254,32174472685761461916543,2416735833167915194939288753024,696978715322273227600782983254887592301442,94230647683,156867889997223168094216690581917799301,2476164203885642158507327034246,155536227735912143688523780867978040202,1782841615721532024067781432203,308313128739163604153668493,308312391481982578569745294,25714074061436107202803846986957597057714872580374637488313250,308312981921943310526550947,13827670812407430321789372811158974516642255780,32764300128355721909158,3723878398533314149815147074471,3070273862641348312204681221032,308303831273901288814613418,2416739461273719729718365950891,696981374102783355927101626065837685740460,308312391481967185406956461,2228558066273847025726294823857,304675870953345364148523954,25151386309447765522154606459917235,3763492480676610673863373525941,443691420259010822885675958,3138925056328095945158977101855343988027376658211865433031,25232525851383276854760543106274248,212794558696989165732795337,229723652998950395410486218,2387020430027524740010880537547,3842681951956134581177951196108,3109856503562975099224920593357,217630557141349665961808848,27599572119661793907667,24340585098897937652366560977261526,3109858921414632362678089487320,2228552013379490587304383484889,83086567542033778560863185592665510877,287759176754980183470412767,4107742508908418016,18662045389796671364346974037480417,45677323562231731524274072920384882694458347557860,2238421686427551918456736682981,5397357526731373475494443725714463767805498342,295012731672674566862410727,263883642161099218228120454721857393641,5397357526730481009848130093306693315467613162,1328615238961551985239647757752367322895339,2297893588806168727225953850348,5709682307679990442941291343284903423822795768,1747775317402372344328459111946112991106047]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 49915225853415220158350454046474777058656115932691583513414958473614814138045534197550533681070012417163029003417388849472495088708233049998396985930730166237547819331122041488480998347094922622696659479342149753238926924863912670978335530976402789041248711730873450325612293618618090359746672125684285533259587363733110186353995721358051820175692933073373808457853783110886225066900237892072404285850421681667346592876327920278682816054741634529633582654996807618088115412357132303711626083439093968863777742792354500374242699309371858740363944720611739632076829849705446645538377312997118189884986657438216881789906135789734480389018741005943014664541482756766928877797625831207120565607552710103376540860153515350539230649329421513996840273040843454320937301824568174635131573141969730842632192272367167286397533020681123071568628651477170742622461368524246442396560995821595385679471962392718079926656835635483501766950339947491180607991915057655136860080232480550218977754705750393590594580197912922250143605470165556051092865608450216382489328561886568493307024955440647176361068842374403818321503825828341836810440419704246295959877496660689576980382387922773223862217477109634602237791015720591807432872374843006237232815192507384378101795248387937198520587385688453216141621538971850539225392799090050847010412148687495110799187849830438315855611708393642871683158966799644738845520585585171765396013103337603019174092671494477409688233507234341083362206071234306087134151901944349778746116815670159077578498552128418730312769945651795002256379391041473323307562495874197070958417585695491865943595101805276604545441859140327033686712618676077451422304641500860332388688277923154887878818394198417475063390777484947438799143750712203101118480931939155309573978707182498928543439598706096132925486595504450487695776749386736006832227297078876151499837303128769589797976197094726672078989160643422411100091617112087597128011662835553192357535279711608494907606810787091391169082206855084156279562039378801291734707912587274245680556115714886606092940127106177378049313466252072330636246354783894697240395409509371031017600025952651981743638450909913017167400520061698319525812754453557591895931067616258326092781486732841753766078282851668585254886639543233086581906065934452686821418103656662040694741110834886351981987748479656968421526000153722082524753840145997551987766725155481112485023532046238587232368635675509842900796798772949753750456996863143304911221469605868063949844495793115516706893512326672394199417450164282795418003854492938258738882810887002226199013568504264252712247393199001204333057789329981273015815492417618622003004016758376593866070124916170132664639532754801504665833032850112772723356229035320034230105264778406490282792044705681127213514953248324337716089947826027986911138125493470226552707839946709825691204796446478955243520569809771244948561819146117743499115819805184861986846209630440952478096675014059809280330663245512966076882283475458549063451609889046883923302505611293323265016043278119373404262613429488040917287872159649393258154683933100027745572432915737311095083780096554631801839581866570590102991687375922321307450075699145706791238452693241015799596064165053742269605160970746211452670926844558354491489836155794132216329756942999304555151088475489421639740439724078304539059262377670777096801265557084392307531756498899145880323161937890091541951442425351208009343051153029272782545704090210219891973298513299954691266119599124520327558604771085042724044728786933899880232817524277938352662861451003723313968754202822009551921215966899965340842563469810792283777937381623951724324042521612327516592365965781640895323205821308270919231381713561940067848334525815628335297726788487325016397802723825035276738786309509984344788596582401511930211640485569982337144234540989209241695127413905920317444029071138381153057772343291531069021702150229465759900)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15173025213057470253266557074019339,36455018197933184128013,1285060426603059688527158629629281181504527,34831632655242214118417,25962752021863695313052503131853845,2159214076980476694651882574870,32764840562511371801628,297428959638095568348845087,5665069925588325581724286560884501049091494966,1372184672503469469728330842999769879417923,628608254103506612568437919512816461300472569293975172124856489032,25962752060549764262578405214032970,276876482834883922386097229,25151356650877569018342764038394960,3109856503562993133419739550801,193451598171349688572154963,3783299521305176813237878625364,28042438110221288936534,3549179592655148120,1372175367907459352772892260992396011902043,227305653569584767202825309,272040040677724198036313182,2347411190672137388032001709151,290167581445112009000784992,25714074064434744971474952225306577451899612429104711260410982,2357324384901662488107598419047,25962752079892577412441265270199401,1285060426603059688532028858361087620945002,3763492480381156550297638573165,67797605706495997293460516603259196527,30992789678532008219857521034105968,2416720116099134423836301366385,461828554846816746537981043,2357324384901914691888170341493,29856964820279730287453196325000312,62276107467147748232643990811998510291053158996045869745509503,26566230119793120908418,3723878398533602380191299310724,3892234614885201898028365321350,3783298310312817353637825057927,2080011867345974132072969990744461946950794,3763488853161210035830299432078,1344948793871870880752592711659209021330579,20040902584573217726409714872489112,25962742176372263129399068762051738,2278081712621303637556715984027,17525824341162468728607610947966110,3783433726238289540885537297570,23909772878988867474595,374785156793719442013099175,83086648750881012868731422505558348969,3070240004454149668973682398378,3763492480381408725489834431659,1383073708244919693518825412260563230987438,3723877189608053051911195858096,20284568800803837126079475362960563,290175846811524091260212405,696982698705854903084097495608044758766774,33059303711606328693944,3763491271455481086042254513341,3723874771756359709085888976064,5709671416650001142816093063617878130422617281,25557103904752917824381888660214978,229723357652873638582654152,32617194543530491057353,3070233959825051595825124316362,395860426495181,1782829525430318214067821089999,217632326569434120623264976,3763492480381156539303864472785,2387032521352044518912463148242,2416735833167915194939288622297,305895130138592277502956762,160187308845912608637269489573186540774,25151445730569651220407801617880295,155537363828188414190911622001773384937,264782354067670653020869867,2080011867345974147789005645734645513622765,302264220284781517201020144,238184952586128548187149553,1361286335654841096518058145635651657798899,305886127208628989461927156,25962742176372263129407868882031864,2357267556533595338971657311481,2099763938661282206735015777531,388084079850313365321618685,302259497323715728765457662,272040631477986096472167683,2466258269556516533790123365637,2387033729982914386746694341897,35049241881443712377145271124759818,5040545601560716992998840440027482803316921611,615300976753017211059428764651775691265292,275661652363574724636480781,718433657341229006252392696941217258831015038464693519,13827159004460654736820486876101890863656539409,3070232750899231981198634161428,213351479155266679680882796648219743514,25962752094399687247816819662558491,3070166259093691409269766526236,1252388663023489107927883102951678899000606,74445774203715786664649797383481398563,7871280268180495839052870839794097054446156415294616311103,3723878398533872664338930373955,25962752021863695313052503131854148,3070196483124643542324197758278,2515783121436420671368144131399,478752777568851908727477578,34388009943404070901067,206050948117026390922001538526141945164,3169263123504034417097611056463,3644650234838800546445638767954,84411008364206417289128887436415014229,37340732067863076672854,3763492480380742148762907874650,308312391481989175639512411,10142324010852117916111627854058848,196735561181581219042491285537764316514,3723878398533818590357076350308,2080011867345974151415783104578533037741416,36602663981589582615916,25962752021863695313052498836362605,555392667169343382335576779598782557099375,3882326258719940343936451810673,30698553024673011176819,304682366351142062699189621,37488324131594596029817,307093723817705459116807547,51652612997558112589180,37635645810052944598397,37340443892473248224638,35126834603619243169151,2387032527107626839289903060354,1782829524102062568768185963907,47815762257045511869828,19960278086147424687357187027768709,442483380261466868974720390,302264220284781502705276295,3109856503562975110220036871560,14767377036686598854700555362538914,272040041236183747312162211,308311652477198167364375974,291384329711228145885451689,264782796915679820830971306,454574999820965605759784363,305891440501511969968035244,2951402603913293970901254084013,10385831803403870950976639739401646,25475914766627096899858905237984687,10142403264408715382376749642061232,3723877189607999037300553323953,2971186667866548685143282324914,1109328479248702872074074789299,3783298311641415384663353431476,165508034338067274143522561617041167797,24015492193048044501874462109603254,10304553583165017636569135665092023,8600633083084024112648552952436152,10142403270453049909069244167624121,1312287004208619690570959104773857100633530,9087618921352024811390322480584123,80427462265716637851542648959261775292,11374741332933244481379650270299975300561900989,85080409565416877166995646704291878334,166172810535768285987940306368754324927,84416120135610193864954839932163855808,80427868191265308566993721445680715201,57163132643667681455728475384666265026,70456386216586847059251190246918002115,696981371668389068341547059906725385377227,680645826161777091258467349894991757743564,11017880413748459280021756821780400807859590605,90989450175546810246625740671404908026096034387406,555392668548685893131951695983097139041743,15612209517943605191394862202922440310777484752,15612209523925131172426983630989572082039035345,3138925056327649805029766477900096087715775529583936476626,128617809089700860333219428829049656055407378109911,307103759765233473282512344,305890702577699229794440665,305892915610443749014705626,211586961295173613380834779,276871612173769171545462236,276871612173775768615228893,2416744297419774144188359546334,11107099728096437515142092565181158244455421410,2505877188731221021286993630695,10884048715314325628370259342148831695450281448,11107099726102352003803710850100811697510553065,1034579369467819038841053241083052052125164,2436534410725430145565474985453,91354067310514207902602424112545750177678647498222,2228535090779325331316591236592,2228535088418015971499210839538,11107099725437413170405043531507002381235262965,1383067065512405380930203855465059253360119,2387033736476961006795447834104,276876482852902735050085882,305886274782577214113617403,15173025228775276867791585988449789,2060143812922481788996877981183]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2767981993615022793891711907481258005929397045529947372665599065482700269504290612580864083720914328618454428718203958538573721067048890396852753647798496599449425675624043909684889804136597471551319532829120499430098196698629532398664034827756438180727369689530560319063873730866648492242554882944519877418752883981152941424393793483946455088659428215419959420140681767000050402904700914360491649776876799601594528035403808438094900294141275239361148383491587238997385913433580018341790629948678983319613268097230590749688207051473781594405502638252578203257301251854720306054841256651009172363474199861570549591560331435394628794348186317478309654200147150312125123317058217894111269605088737437925869367111517947863990003257268981619907922825155785690054539210718985329047756653193232612162797015768831485356292233958860440961698673220907624221548293824382141014700982792854181161948692992777574721867347685753067201525170432284426310648239708041228429779556805456578624706258165325184898012446938684389739300184395064293122557820929963278268621297872581294677958648229070759014458705731330813032555798148230199675180844888572850294024086350274267871554439946545799488939829515967357147978201462057024471142833498993285086793101907424399288500991447099099522769278832851845135657429522192169611191484852175045297068006119139971478694833391216058887814474956730857606661842582685005338599108670511240893078613546079662601332104907828402902598907473328928761665851669046993672662009630601266686009496291549786314389932674517523270649159308244136749208233929127832066934445239064415490120264227165736070689063846825951457931442817333449008372535090868783091841397157463656464380992006890417314419760896499680601448331627914980053156620471689347447235189266262769618322631883051198830063798702791212858796691048007442054717234464105141632886959211245525320864405384382390499971425356399586675332714306181369670625643455361910082907217249975130717294366739036053418119923651164302836158672677534080971184279787635851997314136344301326313584177686225737574412306698972514886631342278768725070455813514027561088181710333361049132816613376196976510546054773435923813890088164054923918171741219568551636298607467385722042243175499713298689400803859273264277159224263052994987876664351179113055398405862897206150998131505734839244167479135803833470555071789918384290950606947895049216611730116856841054856396213552559113383401342128076693503917631839048675714628075833491161166536207345988658507536539332245842961794436761838162467959379421590277426876016202491866344999806648846080995543999916766248031088924658191909677942485138371541657506423711975167857840072161599028545817649172283174439256141684084936370630169083203627729272466470506416990942442095918840518165194314265600646690176224269339042507991286600735319775990678046331359297753996406389336431463378248416013398226305191002383459712078634423165665151241561837807524157485538986441802065133734993286657103348926500319719185258324507124634744413273240825550157401379324841100508667748241077618170037278157498536684524707773588407445377541966278095939088091989351147528556716550821512359051701661813089122533195989593578125720882954068392053116362890550876523901143046077483360842343691131881661660030652926269012302684364810548362879433820668148368196939517475412359037461826339675623042884739241121825717170768688504627071515905323365137885936866315338081208793382669801155552871050457997026441507684559898363283866168632930406033150396905345315762829474078182551054799904525443213634118530245343046466994059561145279305794200805522972895856907064329761088455670321099050893274031402826661775068486223454686616601377730641056445195320402451691896942080105080061493232119785877817322)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696982703249431572997200601909908598986242,76006114362384042245938581470389719082221996480004,499303630770310708948833800,2060180080992452322434877003274,2228539926335264039821157897739,696982703574187846202461666431055875577366,691534862065506381993547226121776928298520,281713808976379604833343002,155537363610281951728596134646691534368,2228560484568226127152182826539,27451997894371758937647,51628402278412922635442811799075227016642788341107442342041165,37191987010030463194702,217632031421548735164454479,11329791360821988454981401644628504357270525522,92816416446938727630569676586223166154042777048663,1743228743095197694121862141529,82218566838482329883022275965746624308399300023907,1842262738935684133750389151333,217134685140641816326814399432902701343907139116338009341777984856378402543212,37488107697126567351928,37488324114002409985661,3109858921414614328486222698110,742390226001968525950471097270484313614967464304383618,742370493098071722359460154794412335732866548996183684,37191987108970669971078,6228804268304974288892938530907557771494718335382041859719,10304078168249422613473980783990417,308313128414886849001100946,142243623358555412074523713743422625428,217632031421548733284652705,27451853801176330835619,224886768858406664768460475,3109858921414632362678088963772,15603727127719248113614375191834962027288454108199234932112261333753783365617624979266,168166490389061856323753023863194556230,8578300830298477092320290844205219413969943241322210653295269573711280596438766156172185509468033,3437771711310319873228817224029454140427194120339474331820252827621263,1225142812748003264251351316212283625576352,92816594852900316525047451526911789324368071694242,3464723426436701194386966374325031242622062979114201138166063456458671,284121477454383237738665906,37488252056408372058035,51026462669633938514302690001786052539976614279917697959139252,461847149182795861154797494,7700017949393758946449085090688664515576637367054503286712,373636918669056394642045010054567098509352716678593945665257403357519412860898,32321794436768246929379,83086567542033780774400414646629865448,1904778083551305431131606239413348667542154690278305139083325500275631885308925933,1034939616005230374255027227161564203823799734417758032626430563061720447573128467442775562239]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 58982383748291010234716004486910067414097679903809082839714644939595471016114340350711142494967841761934741362309475797414399794372209119821638514209287102375816045880217782622034049114146818538833621453375339664873686825511601950585847110040557142048760423649280388607816755994625086282506768777090541815227684245833644609513771574548553883875069813378276127726678225506177134615805510309459602014337164845271838155829282621180359162865637100599359205127317484790364324732900085972903422973132857967281038853782904717807880199265816507238634519140780483088243465069975221930643007721892291328016247045552132366660717891330829520125137194551744759441539980921163332622046245854506375732093126281854059775904097546072475517550881000784705441407474168748401765707545884524094756726330904401151541691928441341962091084134441552921532383389040852338991059924895436189561354307706973025913421835658816244040577321032469692137071119081208199232817708076667255519299284488161160486361390071293090895788369324324530862423035975519008083135150509366059167625671022574654008291391247981604587596490141559886648722184624880031712339321022703501444782442352607559075370891693741118007419002138017162183667982624611555374401263733020786196228040317481550353353996482545271641849836616055046808051234198953438280807884366744046439844208391715306296188328651517330224335263829566904840260015167024516422777302275734419181425037203149687870325588776043687715067222492323609163453758289724522104745179107489186510767139037665919419572790200655756109551185039620451194643830008753917182133019647044517311265657569963375551957274543473517294403018505689327890325608791988728582365094285730234338689604680598780660555155336606219926174167070383768072059928128507211997998565246902446882474572561648186615498324109457387079389858383511986420168644603466260385461206446406594082694648344719383820833581055758958911675200439917275494881558804344677977314392631144051132753155280328088982219198252462523371292038693770365207284705682999326118284595177129570496694343911196526621720926012729063157737290025588389693873332514837578131242250142312813882769603128328297784516850911275815786490257371237540751978457121624039334201844231902585844566788183000140430214769300217406559360398096467924968075738550129840641249217944321305654938768422888790423349149767405009862985881372635113420174123414995449451044093836933838948536570093263894029346208417844997455193865383026251457428580242821831681315407197224955944352989951713837106252732776039041158428772446230420684007782465300631948234815300558691206675926670821266441570871025563015695316421558339355111718817195326765799183970512963629588727991364210312758654077201790157156436497571876422872159609368922459795157521781171955721131091852842375302559560869722274848078193267977302785332818626439676219734500574992213008005295244106075843514426562732426663870901870676526535709780369408525720089426449291548511497094725918576111619183196126189536413627575312024093110978137452273639547880966)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28383014287977896988297174170521762252204841246854139122008329289728792820,1128483882054815427291976250097356114758292156196821257,10036424362557646398035987944799701197735467284,1236237474771948237645946701200454775748410263541094691,193451598099274489729489188,2268180609716298314190660704550,137753666422673856860522377429902136530600011209009,1225160094415779826884457197068861739440435,696982698705854903083654755735878830332212,2545505776507316276906508065083,144903377384701614801874621962836515132,253897639090452466386866302360607136062,1904773560422846551832371452046641533281409830154287305728500149333053782589446479,3070244840157428127491186432336,35420847241015636302161,3424327942089278771176936583690817198931649690899338801038598989977962,15603905020556988666982908951515224692099153736267458664279284451838862249298733308273,304675871025422751274801534,50624433733827787681336277124379980890162179987408647894014341,70273907746766356998977199164111350470474080126980335823359187561434405472434364143981427432545261967,28383337861645981601825542892165277973713102280287017140561179879249942970,3464762925577436298742456247597954093641542842749947452940195834763716,83086161893841705527490742045755349445,316484793043413590951046756109868145513329964428215563748350304559703178584450105055500613084289195071401998691277311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 461482020007982855849172710059888282382266531611747470918107216491474313084643764905065119188284759574453061366898126716095371960530230678482334236534465303759134462570217762002401685152954505787174664571868760107190535694469991527846617262523393771445267786401269045076489882907065253350163109411847442516686601282644348326171157902857585171031932531258779120031225774422346382705034831489837818563525502392506622127995186260689402674205515526393734834696262365296015658651214180538660789669340704131246185406642341688978532705390862587019812437748909136400540024458678858553421472850673990990302865116894797552071710103583316841721652316681789064394259676412302344816083461001429086529262117006437195217358852694366627102791138004592511415626992600098070553289637412195259648772084331707231467555208019965451164146876775176567428762855668136207632199441494262311711348719444679163458553877294941332130270710849909138446742521413540630797981497630299266250464793017867068344458617038115523075378991319863304170484611082827826471272518703506643464243432136762886478787074516283738343515343497279456817375148667097494046490339592758545117236552773152076328986553373366774179073293245577585886629525285598319653551624581298163534410416119929603052834389283909020082090644057232050998240206752825108403466672642999422540543497858862044581974028501755959554673089507116014179226916621731097553803586026845730542098146738199974420709329937679683606125025498258080531015809166164196037931588906245508124693751410431665228751346518369929776460177429804897689509018712338763785139655056760400423128539755133232463158281955527978233377248929721549965618162321219404071164685564772904424747724560735970151878206015483602891874765875707897217568061204607324878450677129821184066729433964013874013294760210717997503698114174131352768093483461729088870321049168959335969238380458032726362919945321238801048822608465194555805997223780219174752896407872689941381853712273509428441566636497198666371780101952818475659651781289067694222997045377567880571386762681037345227992070993655765635671580979519109989173940958840236662231119935720364357666650190766136390151668294424107868726304848906610838131782451537547114714870047652418797685386742212227071826610232084501382839653624607213153513579644974359682800783449991672474588743817170689642899386782787936842658897437341789429395614619654457036052268460581064660575128247405290934066266772316505274720233297865373975470579320074648673983755678407493641170811284151821664668314264801170783239699139202559907747139925151102719453928681428806857366267951843049555801749263727096772879808796351484190555733411736779220950687273756324588804659482037280738825499821351572605331770065471032375286003892620741771422517237734154861051218967489760835921294364107596089861977796321063830373072516009848011028753549580)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4316031303732320324158857435616023886352878099536690027203,150907894869622587603185731867889738111368883313350,13871934742031161713619331778801004199894817486,305893359197109194732149465,28383337861639954922085574313385675002688576847668123725534683721764707034,3109858921414632362679431142118,51026364565954349374796128533006431361653179200328518742612741,80427868161520897701195385231209962252,41524316847220711495526401364147279643898138601617842880578730030169103119,28383014287976290001204078406478015755115951775829514200342128537474177841,575679476958987865276113753405146359149246026506880214017175803458863300931847779287047581710947107740484,139579116047406249979484643546706714410000672136005,10259567954076958505627575882052614690029837187,232513653047101767689814761469094136904984192728446815759786629592440137063387,5836341716463380005570014308598518025569296363239237098464,5517606593225409061162473886769351741154393313589203704804,10750249681329853078755514397639325689220570085,26616342517160927502334723380622938683529383680103167349157841309429013503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14083195236827188693362039625420472046388570882781497417575306544445549770336680416584225188217025448097746012148985129608719739169245499395476446207118920206593187030920606273462287362466478585783294215844101676985705552342294294921180207917991445034449734152255746267949608024383111669910405387238438688242741538217095690234958004402036826394607936408186953356061570129559220916871843917978684049271081736402189959887882644765129321675653948667691699292300945722601541038711792014562027203830228723656581178888737472663582788734724911926776909502300904701895571424550795142064999270436972909832550475779189942647942230027302680026928417865144007058101964328021615659122870252829797043944394283791080182566307210181398978902132354280495304988049421120451819601752464315963805544466979647051373010491241034266845857621296510176742051341763371011417808833899949573981436334486508236314968255949867684044774619742486623392190900788938060940147677979571766750699254275550223927187793693868953541200264037854429509752801646849185370256105764664680077122100301841325032981230675342944039739363129972877349732149040813027801003834305975119992714256741518742650603581700555052185508212985169469769336729437002996888561477173270745336808540168890782033334039148958750384245023383778596474738763720941826209319677371394208481463915578218320676781496351053568616226365542041544907836880517403429839377610818572583773019820335542695925964122483959013512514516689143619040875337640754217608931960164485465598810295577414091157805656102432168029844663403936725364005374770664819026381678091470048584082040457260326583488260832265897327842891012615532768571043930174507458895874508771841038342091028044166879431520754694444626755552343423557318631720244534823196173016119901486360377513395406688199974813611984993234218536604255267550253652314262136836251893245307705656502249345825840808153395553203710045660644548526215147289169954876739164670386623423062598861462092874841947758285101306450370754709920502280685277965842360320015358669854530006234725956601956426610807120554268123828961814873703395003752151692311316076768348057164308984372169129175760740349910191056093854458173975828981495234090776586048920541996144091525204603901339914321334834940345977264535749091136358074432411447914994734968263304225232528015168516031677463073701476628741549569915978201920190753610131649696351668197566496823073794479167865104363118959392242737129804268371089858583615130463675595376610535002879954451733808970581131039825116471510669100845233691820437260754860008192682610954586237493179436973905868558068792947644582676806857954412058847683509751063568536278592871332470301123691898315403420623875947227880207002330148756409184797416012457069001112387071414333010506252177624253112290582804659965259421841950311364624269135752850308660478730390220596677)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [82219369643531405502515309589948464773780349787158,127826522024808030787622682164557471828820821827607268763782883728601947492028646190488622,478962957901670937805709749820467560016838953662618673,35356928440175168095509360116460720033882840229156278930545717,272038565226472660842093695,1047148401221480312798229374053418602557147679846998279912808562765495642844785473177778920798,290169647480448267691400543,26395243959981199792339599456222253899642505471158231970440373281809014128,8578239711261468840264199813200986958252601759683787477252065493992121403288819485721075886333306,232513653438037449810929370239670305070211818963027186097001956545354659536279,10036544167209379842176495767230158657600888218,393320789776339771744688596199805149511743224194729944060152913312,10304702164991035156725125017771425,28383014287976290001198086249631094639094191584070633583065202478805687715,1225149458320025195072752434667932272434596,38031913774952450458359370014075742736654985810204583182598714373198226460024143589633393587874106376115396943292,575683852228074068621850235158095385347592391151707864118099136092699583638755343964097858301388061941185,316485544301791124148966574629672613356864044850606894485070559391221798250008151122281555229992170077075789780360645,21238985350516378812735023308482538131278961893008622138484191989088390188839028306940961613501392027729965475816476087426508,6419089453584579371826565436401651180219254890247224493904648634262844711057938112016687735266963033408854605016294429634174275980671926758330342911]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12133077707307610796674885967238800587777262187095806360625721431229641987903436257806499676361665301669001546194525090890846076812487835509302732492384849438717457354259557651010425344525572401552382285825949963686333513087349523165239600648768631908833027556933767955522063871616427139249341371975299064170870258833020291787069202399404766831805849018473984341859651452121445069340366169776341562315610685254150783239600343703450228380822395579330097200526354367087404642717081713774197825422980385699541276528601034224550569604113609430115654313738482837992635867212524290491847568935112141391029270903462529138653700188455713972199979671607931696373305625943546101995131045694098688052912281457326819806762665574895296760641681529611373784318462849227604725481024142075575669316267798603190057383540976052936410462287488208261776220259249100200266869091091650699189827816114730642689057215055394982547364234087637365544851147079604116129934357247676936977841987477335056902130448739045380232543658602305277420224257780067179681743350950071912191755273241032184267802907217010162428720007179765674910429322311542098208296677421906608161410712527566857779970414139058193244153550947338871595333198724516517230329318013571604150919044507841067062250188895477045142055020632043860132916118713619047157497495067115643519708948993048296593899814170682625820930847206469565234541730985061774812724135216888482025681599169362257773190732803591361320824580652852356339141524634465697567729772903211907065856928643417545894048425107258201891100464332230796348998531272895185940221189994906287236760766603752680180460042356002572917991616017452937199746719271413665268020269692655104012284562980085951422952552330321744196692951665371388128508108277772525285184859038778082936752889644442773312114987746059585316522950668184759664144153815113882432447178935742154422463252290601625815172560472602442010726453960955082998015257319413111222450270060748438721167132228468424547433404280855131767301949157856485090325905807619836062803032849307894280500347154748808903508496692538018197472190269026698265714293434046175227954108962145384539263055266364164239518080734942078701415961792660715454740218239795521355474502684043674777894195460233689800692625787981299881753831031998066611212808312770022321087971907737293141415492173238525214734730413648775965115272471435725405343836491999245274704622161884723185288560382274997929023653690409769510925348319196782542351996150903469289434118150871246292431144683718984773764385123596888488328009859520533339753743755788590237613024212352722403266051189017486759327163556292831500744523330781740524064575214780338734557293554514045723971445552969480761181262877721967500195748251586884818088697739020658156381366335755791839940359258630430309668769522688765790225743556979632282850961442036612474605923260806428920646176)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28383014335697930885123214140584754036891091182004109776130591025047281317,28383378301559955648045266313908305532134587303384757536393405377180081988,168166490329629850858817112440116485960,305895277099934347951742842,28383014287976290001198089903519052380408612177227459230669088353879334906,2505874764828293120124231491580,18986563950709243304667852941434877,1047162825598787606798151298765027057442894560820505657602356380987246120757535142313498255359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1085350087331825543693058679442837791204897752222739401514277254633750968398773031035622410020812632145366913600370822374950739863304820593289843623684538745854313294923543283698773285934735797599568542537256870563357631613500999808188823740469250707090671846585208779176363163583102257311619607464725739155624525770418599519173616304011494909853859878206148809207064761440116133883304311495546446727224377452623044955123340595315347903631690691972042662866965500060512600079196156674367441532912753194602432924432170999360779545415075615316585568151839667361569209945683576942088971620341012545692898278605085329976978277000785825229959209392955531065251490761680404091900792552014922431120328204261793866516564432795101826215626993490479164221971473164551979721123889397130978841159214939730321395511368370179905638534445069840245424837549688508458493207278949998402428113469530084141675054942187040210570246491785036981844399366182596381610436009378908459450531464883033115359496596306984886136935230723208031914335285425592123411494113034385487136630254622007634724657081277206509594973731196987694923541911056192749430391981191031130149711129712949185339900867746464101062885920624146795171517790149114919664986186450642877194513054780684088829073765692416177237814720443061968174794872618212161267572556810240082224652439013253571882705169482832090613574844667728652043481269441696864883640480441890643615727813474846912105534409625924271194682332662463774774128773605977336167024107157934620638849837304770558475114418485345276730791625773031347510960657402383185497247002907660145325806579742868243092032671782061188118077574809098884743255323110744606901501851500424759218980172771821802482735450712207452727567665737077199244743414626991917257368028972357275187998526069792530231291216621670785507446928011220954957593381990750625356059698373596091258632141868704062776986543298844740473779707098862982873816772553293872848023606880462723911440897185112829001468880413180239364360625736160500210181697680338179398670195350192576671900223269262491310917887886507950224804809074980439782820623261002495953150298743080866810405067648985852463807626364123649105870502793905834652349283309659010271304585194187722972169038049018077031687950930463603591927996717682869338361463554422806380726731346470205666968479202524751411194671815192920740199284463577920525090729847756481698308831615946797755686872102121493865063971196969027447335221349941474179666445053099284059542566957111342809746743434048116568844353848651903562591321343028541853759954364133588666763688683942382472340430257370231479502078483078438449509515052733630255381022287983865783102564907392499906036470383644416918527380103818649821783055847211743339365230549675474408767582953846161747648901081206952552967809865050826493185)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3464723423825230713036875762894420732311302681184372996308527943000146,85080895838117053599132995070683750508,3070233967941727076852239114351,3070244840157482172887079788656,85080896392752877120358931538434007155,3783299521304618261330163114100,1328615239042711351140158763148775758897271,2525695107773648283055474548856,308311653576219420471173242,3783299521305050719057461846140,960849276335010646989219394831348487276977704111644802,37340209683300512243844,249914336579003946905232768219685200006,30992779758082599761027457554030728,3763488851832612035582506213517,3763492480381246611295070232718,217632032502421442363269263,165508034357877941549547489902951276691,2386996251363792715008245801108,2505877187107222980264029986967,33650104048291151487128,31288920806856328880282,37488252021223999971487,249914985735011543643395978575168020640,3179155757435102593695609921698,270825949751560991858008232,35420883269812655268010,2003751407858846420722367051300829188858029,308310915688318925056417980,291385954105731089848115391,23041411559657060924858603296432320,85080896432393562271902303833058975939,423142632894712304760725700,165508845664166816708965244810104021190,25962752060549764298616001279271111,696982703330798950301011905231397888139465,84413847951072157462230217870389256394,696982703574168036743981461126198185697483,25151445730569651220407800007073996,305885831898583260891947213,25232585351094491385829108791877838,3783433712218764051448315224271,94229995728,305893801648711407458754771,30830500685095895032000235791360212,11107056169294772185209049125925942683269472469,3723878398533368230394339827926,3763488853161210035821708484823,4278471909355921905637561999577,3464748113022332569327248401283492925661761096229657221869964079571184,15421809455586652881155566291000624305193414395223356610279912415978826419835707072867,19311122112404298191667244394226020,3464669121973971857702551675055651811428246925076916337921476382335365,85075865770817532749033080858889462151,1377623208685944369152474786069924340703666,127827432821313501984850190859832245434124280649197748698665360776671691456177997104554468,5890264442477191342531359629542190079515941049970979314044355481227391573086978384781072482688339588942635517,104453505468044529129328079095657716663683117273735895910408892230680533100920955970506515002949771775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2792641623133093884040182271020307073999090162849663342553223971939357182042945367276660489139081723759308135919242671170236334331436681226900408031050824098917539944611023094855603383929950066280904527489165127262776024953716371123059682900744484544810547325061145272483186639064844882862509550193185674513067343057946905548580404392060949449189520093092408689052497531909993529024803270788034517412644906128263140664202729811435603118476681144619766416984959794671454710823694774804135383866255441388259479643767856850201734728435607034136218809289652875332453698837596983766536915988086314317759727766932879835991214646582374157477118961310280187608526260199729829114805801503606728144676639920553019975635831256606352796338774793265933402520620811922030168641086287484423731043936995534085978688194135308940079882992637672059973102112142583469687084090199842296926730910781358237238533693803084650810982460291504216299402005812819398219444810470702266815613429504067639609876002818957883299715415427498031986512316832774996348859280080088219226388529012020161079527678658621848616789746242840673978592427888888840886733609539917888529333497446476106670289525300647111232878399605859098807610609579626146796079599703814387491817714652902399271155954318140926631747470468753780459379586634280895733185402021057085038744778457795659664445532144905336742678334782095553885649977282761915348571553709676928031093579052904874630412524856169638065974174101521559804534555071110677508461028394233123613548085989533572982984232302657993401821666151560833586511187810810209142632404053026596135494587414389905970046445617882996144993360648234014405696713876263356571169383797448357299073759461465176911737594237808029341654911426538734532731998187703136537689021801964482162079222663682525069323268460373039371559600619802322716807390598437740481919779473097957739981442495203306160964752293242152690308565367269727102208306870022908911648209741603733787207315825542824602648445930070398062342512100836254981115616459227130047805621637999078983554590851342266466988367487452229310447751447957606763641877427255027443657827019665322755215544220536965859669313163260185796778693192093672126613656223338549652896283054375823362179567102316116122026336762307948001153251904768887929649181424132831564697202039715517837052674151527074621885126893670142873568803508607303703835882212292478048624517555682921892682998647117542247344732440822928189482262143926712580865172589177806726031873933287464582788364085806945553199070982018612418031084005574818779349802896544831568356271346164777566216741515919983676327597956068369458244754250134076461920817217720655636208175018421702288332337718174415538591577034337648492535166206437711062363877771907726579655574496226826310222524448765048367577146848589128562683404263442207438267991021241321764769957444242639506019513423727902215703043418581204191200038141075535813495430236210852372661982124676686738085719238141711498157619978675156405772653034090242684938476331456980332670082506444)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3464669120166117482131631162671214163911200684012041830140758593544783,305892768649057676350333521,84415146342203068298747389145661809236,3783299521305032647472266846805,190754603246716852285996340301414572633,3070244840157428127488770417242,1377607923699807780424429990072978085913181,217627899927345770741670494,29856974723800339592247008747102826,29856974723799454220641849069544076,3723878398533872686337485447885,691528879971449522330355999681588249731791,3644650234838854613822638236369,7601540085918316944759636296580810372331460348137475089149,1328619227943643245838070093899788701016832,3644777174263631538324915102548,3109815400085126236027799544661,3109815400085126236027799642966,84411008364206417289128887436415116119,165508034338052766886113233477268284249,8028845450187478844739818860929165543231136604,33183804847997072886505027500450657,2426604201822715916414916261469836097807825280003172795666890452313036,3783299521305122741461758976974,3464769507595788084427728686890396137477936123987697443576588612314074,696982703330749374670115686777269047829467,605581836339088785238509753002595540555082698064051802881208296414,295010370147117773816505312,473917517606792294112371681,25151356598886822673028007270130658,20528185551422597969762122984989669,33507798487274139435074069147722726,25962128096456822802567500238169063,422945495355570764990884491287381261090616050734390993932300231658,3060906915510955966125429692923542778209049845816023382233461994931314643679847423]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 23494763613192017314232532320744347888523869499179007235417389141604127920078488682793268267720869996912844774300152651482342758445592222077221755273991896441721212603951715354684824683516246919106555883852316999403944125552053993168356908079058464495493744904028672331240151591435479973051402204686392236250927872185887798846541311861938658526535480287611869537963035370276072540202200924980908064043114259866134474304866947310128698268228478934172762345883867673964099329588390674180893000289604556481709219260350849807116492517382910095286369306941414019215257428590620252242445849861650978165367924235010638738632315335613845284729576981705313101634186918911073716861740490819322743110710775611846168402623077306598048358106940070183210635521570553578453154247983685690176649702296908714354808406787363461247202174256774776378404066918128508685019604773639703559753115210938746227306601114476408329348260161237663240501368350995981339495443355517408219896722178017322939397089201671606410750340600162752619330873179694570172825231918631248980427033941816530326092079094182374395630357605669667544478535296317232972795641629316217343788853483699683328965515486994271150204188668901430168058638172462126246311562493140637629727714442940729312400972237841450553706285756346985907818861369865085901230123392450618205443782262999175810587405763614749085154242691106139345436558946666993571744221926830753748688743310384804162282676589227493647249902488899680939266051958054053001796400448477444609890029399092557462153600571881563838600019890803634532360705226484922630160518196394666639219324237981921034249665000520848627816946872683271265696651205944577504674188627424307624176815325249078095256367109047689015362585277927712873346755894667363783922201056197910660934116554929178364677532071676467089628991038886326454771413414449671976173514419750738406516090933324479272587928790329845711943886880768147201242953958606185544857416366426180623608774344721143145537518477717518517423776424963377525239082277315153809614172675966995899141482829460002524244892837509692396667125498756211754567454335259375214282621376875619268095368267633881394020693416242469297063631683321227913086146212454533333755251460959237439890652061441978368100839673527239963712660124266576166663191324492437170468014354248274799769179280207614521581051059844070399413452618515736964286496453183251322980617113937345132318537279215031986660205524932780843164427657821063213516185895375441749508529906660289245184115579211022437805181324870097808036287110748026129377081330560387819585434320647152945381475136963357213596745333532200996549573518499987093890979259327142043308487340944600536587023430296255315270287593435108925360625459574803523682614177244319246223956563494555181901760285343106178149207539530050780675723361960414614433499940206117023249398893842671235365976529180734149332)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3723878398533530359980925166629,3109849250008075445639591142472,1687924172736055512625300706877805396534345,1109328481019049873395005072463,642496313687226693044080369734933701207123,980081014338009270775059137010055346529364,3892301097835224281330818884693,3971529260349488618924362835030,4040853910519472292437958468696,3922011666748075786047642543193,3971529268319490997043607512154,4011143349576623165840379487323,3892301105805226659450063561820,4050757422863752956517906785373,3931915179092356450127590859870,510165873891151843736201171036836975649220372367099937623479198817,31885730681728368820354685453902946,980083673118519399100934949865848626619491,980070379864946442457597947432342210618468,119639607239563780586154025749323392101,980083674092193914413082402358827340211302,3922011669256616802887417865319,75530502050499799250445957295689750719478672516471204815774827,8028823664139573016859289009265265320235508844,8028948908656068092696797700184838027505509485,7871435912258731417001575709177045499938101148896893019246,268409573870058940658459760,3179184781248035059235684656241,296216333230312001515492707698289744386466947731892429003981792370,8028959799020063963227816162058742427321312372,56377825827973983315061,9817805463238320359483404221981815,8028823669456971748105579980835895673098544249,217629080518937895750247548,25962752079892577412450068075095165,696978715322273227601225777172449145660542,8028959800350995721043191734187253642077348993,10304583293725960485686936882619522,696982703330590918345677525981025524425859,51629088920224311284798076267607741842126793723807004120491140,411052931922660649335399557,20690375489098812167632821675500678,217632180869227491599459464,25962128096456822802567497016452234,84415876746691316183847136778507494541,51628402230519513980103666016376663017252330183196584155456658,3070215825937757376390993781908,85080734143412214383964900943617303712,1285058431381535300828825096431280531842209,156867484299484477055626486165603493026,11374665093064539861115075850241315261124322476,11151407181958173848295373992143592318597473453,31436620943808122168495,302264663042668083249226928,8028948916632328681618710944196503638963856561,422933242207778015513283226244678263074317641164870367053236577458,85080734143412216745436372754591622325,83086567541981794307879884374372820155,138856928720344210443661032259848856469732942783684,2052668318001184734998562443533142901826763,65773149525028771499764264929745734795206253028561,1208826539343171935518875293334841816458450,696981374102753636903678039636835883295957,374784271350003903954625755,696981374102753636903678039636835883820346,85080733578840224238141605506566137149,3179184781838457049551477843262,138856482689098709309525602947092191039828509238593,2812787174748600644567533790531,383169928093762599102567739705910574005557315496748382,252580904543996712395385896879654741346,4960926403290134096725837972010660697753573664395457086854620158043494,229721881895335532666103148,169495150001949649677069783817212536182,5709557043887336460706745237096753496386053495,3464772798604902726839812996828755270652965057338000643604544047982012,3763492480381408787072150283709,22717170333583424789534391629161918,3763492480381246578311063053760,696967412583883564673603673563082477544897,17530454762476854547553182164081834596341032391,270825949157147413696128456,1034578039103859750015131912709067482211789,62273263182363030876031264595284396135807351553020591076058576,32129119596972188865442052469335505,980083673605465606363897633511916497216979,156867727846897155285511704429425468887,85080896313486028537091022645571659225,2426605850140101477841686694861804359330424535370930714418849151624683,1383075042016095912012379332831121907820017,3464761280073001478397517912044477369199430178186941208545500607718899,103904756628959606718141834128705827849695643603781528636857399827496669876842848605199166941460080127]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 211538859747946708556658909439477629628892075585637772600842596802034244154059214307917373340082906316905405782099108722250704020138895540258181912760515968726267905676436000254046454175571791915400446026194717728141800020605968133951330046877820390313649980688439750858712575113760379501665134285546170359593505293314181653564913392841736990633888008690677980277035531003373362397229520802637319792555366441294253124793155241409712858594934046085289079288069771987404496616277349783742807494505391340147793662287952457874343456717147442068064705944716639064535666213253368688508906970784126950969789065632527366908118043533048773408169670252134965856489921129947467880264070909244431027136461957954047095042584692293488979820147290252148291739698937446366596499701139228542110793233654700372115306216749284826694880575420890223615991707804250040958682455105651550845560522945194650266117606762604614480591768079466123660266047348748748366021465401546804784495376521434302733650983258659084024234237677991667303067269544497727823044502195277432011838437142114792598825472227349981532316734224523632513230738926019792663798629882771514430069575694761425425002951872880594114153868842155786847162151553851380971863689990308229930796129350630474726667923756798272752074202741609266994329944927244909780389456329113671853146283340539683511650309068457841259057836775720696685615274386773683201546929071564936117457151277468605156246373067698399283213180721017288404980879386834521882728070167798236494132707202759235992524446971131862359690044030083367071747384713348884992042178737841107654714167589753090778451971909679363809124524467568057630875062617521011531552425235193667371115045639365776347539420838176248527327315433752189833044938875159278229265149122650127510438275854246062901014272189652179163313625284753285509037050031764872041558945110745328230555547384778153784632871268421981648550583653984721732108103892111469795323993910762484097296590614164412530034534620765701898530296116065852024428579158971124316628384392697808739013017366369231433341248059487058984733808045876925699060156591327824120348191340346518485463844908961589400129208951432824461186874910364784833181916404842163591376510278272002294913491429856308959477391514853296862876112142504503929609775279712265072350009972145975011741308112476827046970787563032858473662334274400410489289338465900209744285557336992065038342427084036764044189912572495759676742732687687762244401118986407280220567464105257184836147903942483424822629650070505401093564020360524590589275145473601364887807773598407074149283054684552993493892930118712346360346071644042657001170457765216579181126281136968606286800167922995824998731736766935399809069139558244901161029369216242449539330094518563783299405019378520120704045674219908356419636306080956668461632857420204391883413965745920204475829410756406799551400030128941184999597357366079953752766499389714498378992098559225178451063786416531279012859321221792701859354033280275540960480178581225263186097833011986080344045526846566354454668263648437704139419898388208117864931501554297833853216567816945777788662977871295020889344313671346079449959597893174755777767485040769883699042974486951495085)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [296216534440894425528888313743309576854774816443239082983006873123,422942885160155637185868085097843791601964513268346942456828175968,30992789678531565876379096182630002,270825949499359412725261939,252571494337902819915676777259990656629,304675871025422751274804854,33650104057087244510839,6228732410653436182944947686682696976793427104308283745915,1742410557024507142323200684293405552191105,8028927127924830967967317881310944128793716366,140912772393601933086602355748039992977,696982703574217560394166525177855936833173,36159244926871381771501860014790774467218607643753311563097761,538814737303128566913334122455995024167486479441798829,162183666145628870042725544627421128367,2763299789976959848742062270128,1687941452213133780958433366118834453653169,65772123560088522651386411997039038728208923109042,3464761279268453549474968592874996804475141177272269517826933744642011,51629088827436495333933711796692199182635417371891158832031708,51629088935190088051066522150013474529141531845083753360566237,51629088899272223812022252032239716080306160354019555184388062,51629088917231155931544387091126595304723846099551654272477151,422942080612226714636548915617278093757302623316475874421903370209,1238086334215693915647080966114,308307963849053923833489379,459410260233429169751369700,160191284693422927431203303131039868901,24015571433298488598595866087040998,162184477422205975480976411516913461223,680645160898266666897266178268504032847848,980065062466017108832722621930024810457065,1355841817540865734381935370868755934095338,10304702158946406058651975116924907,8276074915343749669611879468181484,10142413177600879592720896649570285,10142413177598518121249085675251694,980081014338009246594919431254381796042735,35049241881443711800614141754648560,84416120105873029470470410794578520049,84416120086063570990265105936888637426,83086648671663730686843616574586234867,7601716697065799667484285228896728296638979251503364876276,28383391770014757469257247921493787416113277185803782610904111621352630262,538814371838494468671315870518205592481026000183896055,296216534440930356181846520368872521297977028872252454549232461816,3464741531004225884146351104374608239299982805973852798417233412794362,84416120086069615619363179082762070012,5709682302358534665196232754040957816353892351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9534912905679093407468241493456609148151345202463574395937793908025446027635701568221819723834258817821254744437547880890211254984666988625392910679996066681004444528980631108829833013044613007552933257949694081651168455870090310946174299394038189236250160775696443138772558857953477162267129834873562876416421884752645687801289279004846934221568728589524150551227232945771727340703432598718543687650154948452564110894771168827337136346217258198233936944317355870846388579433197423343000603394266658957535411704147655242432709870050188393274325384757618102461037962252582430237112775492875566731355946386014508004718514832570179544959120731518176878879597540812948191076942250095171404619565068432922279264384809432213362494367469427605208522968607061396364270155640072604565324605601726131489932949997814630942959521471378172730758439272051952577616159736882869300008896179910906537077881830540396389744069891461039906855392451870490847748966762665093597648365404700927741548887723696585283211344733306869947248749206034661519398394854185940959123664887952195426960741681081592359116161405983572346371364135798059827057351528108298879490041598115261112660019835821112073421516656943400169548516316230996861366147800762164030098345828576489287581561017979799970586310837983732080718887378432025032235086640079621594320217948310879691573661427496507622232431395809814513805407984665681738423069995602441494862628681773251408894641602093718054911843859961746937228616722808119821387507311593205789478109442769403129309721873414189289425974186181337187334852929210517635802362945250316723375547383764412810761966793534677704344277042327091930855102541797935044810735786413259071270345911804750434964905886915274924471561715112125394006928689897105755839873581863459949194406317084075886633728138178070545112887276738321797983681155286823652290596827778382128778842681455676594109501030134521836643954343584168536012621694868745918460566251808183101926275362142191872017144878608302981339804739347001196716642208981481550293983423153884205401179273644488360306139586814720168635560675586782880117916542272550976628122973139746489405333073496740438860653654044503734774739481012354418426112390634768264731759154279294371018626291336691172291759196241717136279683746503758891454444759864509671289594276183925518476955263485632075292189704645811948447096683079802981111776181813930109663799381161582654024207592394853719048300345480628004424612717854750632278333340962528269500277554140540656086580304529692308369690849123119866404385853018906999494060098503004485400991703751025563951489515959804516988070833362822451283452883740369852069960709829285676043778499737430631615515365271976505815123482481733887995360247423880801155190485068247696838929042992683660142887739799510355249175164363512823851734550958625825409703215203159378360640968312090644256399685543170494024981150059729882159316304873469287320738154421678349246639257379834678200889832743873526062624234795321324055375622034772317646518618591200248)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2314088926490742299400964693278601797707838,628645014159886071963470845433553902192076740432647062730197215334,2525669720921750189604904675574,29856974723800044444341829394278654,28558900523671824005096063351302459,85080734004733911041550745019358292370,8028883572447777348163918006918061929118509511,51627593042941652195133350532383084232101911684878840565246424,29856974740725743986942751649835481,10385831787687245000189298854504922,3109852884902137712962876287451,538814371302971657674714181727718520584008905687738873,51627593054915004671253430715742798889672528540831894666652154,51629138010986454225671554236387852275731873748552954796452351]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 742003257720106957079798949459262429081362268832653351187115550490714929464733520547083778141164545966563740981037784106539276790706638714440991487037787577422633727610218177287908828891104414258393758610562144764417176714899200503065773202958005805288451637403349102160065016313591111297977013043677353364972692899051874366450118315223335775362216807821934315369811533447032411887127232908710535047120205133502371548608445002020243541001903856724578325593661808519770168385292177160505183113682008087392787297803696373579072009183289772466161032597988831449254335889786710448144820400278154347244400520005985821245238571317043039591693530495455666290427967509589315961114355838284720132395284090767772587877362005205105756620450548201532787060146150358363493717617038040706639521674281143940483346040067345344387408650952015779145758964884445398460961042063618664180581162256050703829715857147294029601528339868813414380561859218907375499835797833058808462398433007199069970534699864963585867694616247989509773066513538951915529517399601079027787533208001780409428981185251140926825110988523490753786863257254557812028570296822204914585383213047103596002302166578583536978162876636596139937532545676462734714674602189043934408155818449252173190158838574388529957946652722515526725471260692710680685183587824173167082532393362118981989675849105576172781505753250759225888554935218947180597449256952194593384295137099555814695776075296633809168551514261937816226685221433165195523911194710608477394903450438983620653621199938451354278155539935316673515333126213351654627690886931142454168364406616313404931234408034104193911691252651061624849525039701131769034543617085172357210272150614993929973175258944894263627073209624310060117062610573505367318587631103328137755327113664940222817424000520420652731250005493998246498054640200151192262607487360103670308503857701070717396320967281761340801028010372166879417990380202816182533811675028911469942260193549343881677336542882709254850943888460024519649956963309211466670571183120612073662005986497509481653296797237307058055161559257606682581565574716271283425775644942907457798864651021533413190792513738529244664069768213969948560912670627301137527461776846229655169958386079962348628654482590888846099506729032912419742178885189866339962974342537258053435682177412669433901232566425243737323739165574475634140447156281459438544394433873592864051800695857334860154025630800496588037542288982989566220266071661612661220964315596924198097984761413263996790585823709656870337628084327840618532036809637351686261586447174575799172483911593713357050146124083970075151607313038627351908485276033573625820161502050924336564789720372963467675573672626354441611710991804580122246479652472671753252546283719623951215482840002517077006460666713022226104594670389676592477620380275788469292474616801848584101305173906181893762460459072442858150059762701756838911029237815789)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696982698705854903083654755735878562523678,6302196416374713402726239078065829615406599778844866947639,86239034614556544972368269259655990789195521731137,336095397918854265183119939,3367348036162021218834153351748,33797804220431612357189,232516635383378491615279523796203120341865788964461438484962311650104379877958,3109856503562975110224332368456,30992789678532008508087897186347593,1822459324789465032247671532107,2693930408961318592595865381452,307102579173612771977341518,73923564006241539368856290970382443085210406348222940970166866,29856974723800339592255804840258131,3783299521305122776650426034773,24339961177118580614634365438306902,33507798548936882687172607150041693,212794558696989131641498206,270830672514492581113637473,1350364064750464753456667450801515449035365,31879811257300914449004,28383418785908579544283152860183428668568487496285847045896778885278640753,31288920815652421905010,4414063116168644713165580026127957550000890861818025093749,383170292175554483747653374970550822780598038802737793,103771166070794990056557649614622456307705763474062,5149866564128759205556052216801332949319764334780395577876819047328408,628645820816498926459479030371256463540010294772997507065041398425,5068937328659632046643413130711894680291190587423545516827966592920222,76738991254134389039796247067680256345210323833075318873893539,304675872952972190299073229,3464767862090151856428631726085506968868287700165624281443454791101169,1388516235275715175860824343770487735331570,2208746185218627072675532778228,3464772798603823820046758190993054640919802648373221182183044836928376,276876482852898320895093625,960893856550861605432375274465199107649007589184678786,855664523293774024547962672064008964902563055056914240466138323458507886308397403384674729587037043895211,23041778053987071111786897221495725,605581836339088785238509742110236161148496918806349059538024606639,38633470989226115394177499547522481970870765612748539939626962526201724376271167426560442764499149180113229851622,11107099723442841297184028999681840543543471081,2223454198052014770352038068728713023967976807596176858355638569314649607924263920,42691825950771619591800251610213511715275935248895169430279410972123631020078105327594790412539875572424626482175]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 21562247821237416172914017847640169459409052570844647078248261478073990157584183314691507791927408149872313982784408658504955266658219167779621545018734969202281897586554106392287680555063795824115184874362025738164162900030824307667598817389159997525572005669119777991136116707341168005947172305539065594609433876745924904939876066596313340947594922257634117847552415964682718733490646347843436946575212875914027624657311773611632027401262617316421556071693367438442536549469570301885850614479014211751047303982413539341010667335014327963319116222157510928367610830042602808116088033045557678837469351336099603098904075594255156889247647890859522573486003110749739151682988729711194940383477247600323607015004470627772460943181685134084906929861784467651312207355962267383251975702745960938690219595138430984854600716501874386650287856747374287363587651709581681198078602269069644658213076278399782975028961801898030546478321702589009039331739019172716125090105752540292074319002316782994381924263058588961308741551323789050978313644866253574806892225073692563461763326465561709546865478621310892110810479682124583285376477463951780783106496617381912851756510573276872984800233532783699981196912757029250016203057269483101829879958176271244231182864665673751246857368360302534259218515055534316277760197906176027741244455606601647895731537202158000722567503351609484134265737598570241410125427906475084487917192268309197451239788684205081336745863275139691133079593966490318166755839503885689138170375815211707971740725660590203176680686936182306944115145834534736797074862892611691517303774075835037244978679672374277447957853938262373478921850770617266804688394899404971756712544268427966379277826321926043778832322878690058869636435398275589130951905872998150064528495422743161143749353423169028852779376745932259236343495533221497821053666450663623359995411555743978477301320092452735627974238767443260975763847107626042227741017532506338140181846221408463603297660116419230939462691091334070114126640776096711915313787660502562825506096366462923398231065201571532191099812833470022178270487317115455914302372542116631808943311416948155262550937117108211865957404980438811674597243907052186142433908936278900704055366868704722229606472130384493176589656347400770987720602516117273080485462979211117526395375819650668708432356119978835062447815441831047274302850253115370563260317609709269373304123314177156646833393465256730459274450024306505108621795002104303206485460882086507645769991933460688635147350455778281899738485633788157360696894920147291852793304267876309017211209418165266850100013092860196187854040994527135444460992278597346147877334829801214900163728956962327575494566550415421560701438349267029661805769983486327356458047776029265087868173867441501871652769195374495872351424944135793154517801377052891759050425092440823610281040467500728886390138366000250072894886967677476227254893225840156820160001575798867531937014622956595203753)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [422942884081248844131062249397214058439555548488885520957617122528,3464767852448278385594167806692168254942938461341963590393943414451648,422945496557059241650529732321514552206759087680893206716350213571,310731276192830776774634948,13785099244111340538255930221857962079596829044174931511768809573415124793721578004198840670793215]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 189296249153654770078101221932412789531136511745088972693677777208348678129751634044480947188962486210848473429816975986859800453375506526965510023608118699036396322964381971653117303364613235599434556186040920851731478882475808422825830782807390870225731367533545043048578470712265984773249337176079994517004213399091441586341200848478180732237961999835385082582056998914021401816259434984837465251340955279876836814769779588585452234738019209326245918979167768841870385402530499016321895372339625464933018775257638876819572910453688427191585324276616473033355617819949766189423789690532625028271694552051805699795249096550244049104431339972319165740624604509597149689152685885226515449195617000761999554109583552116441426431920623267227584823276172453148597402747116440905374470820570065509260427040287774146875895249945465986021684347470203197261295632456077079552980350886765558531123476679193471000007462497040574198007668069751656676641293924256743911596567617579790944691757328702115006856970197380155815438666013790990812829166652546131796483603472560919086093884292599254298798073012281335482928061756076185251503965670458210414712869556500291246039586654827114713618952648011047562825748426036195657424400172312319471231266948715332363349900634918922074977006396403010302058511696246530405518800302472514912023158771537312287838747624398234874931766064135010342680752075740054242692895036466620917724989835886241469641438076395057869400652741772254272337357541725742974331981679193693647166761851090797984527710548377492558328894985235784774520140855906917454281686981973268851297717476671914846864906911226735553784193878154567894049903342432495587979558891827950400034571536934282891163123631516779163851834712871787026075934486704598471440055868641869636836241652936172920414485389315530710503371139796036739818786902534481870128416841188291902397645612342847446243413342000240261623168996403009776412369161953414018991706981058578253241748281841291547940954435499000939946345239173553494895935703196259116514462081242157858329316611218996136589773822413984949857125402514307160283716308200559685588098057087422523396435061185555372385737673445630919580454456769250149342686757927422229781377723662388896663613091120572535700764207800555885272930153846673043708440187057311197488525567736538393244746911491289366574966930826070935408858425437537925416492843076730049438415152324577264362841688114848657816434566962714822301197372469966320591618224355846886098744779007450578107874500249172504902780193943158783316501291646196555320718134865306063055585464830726382982024473659558421310960456294137421441049985432805582414150018031488172597815677644716755658455498049852732079615758766274504493646187199594882165303107873155347572588261261757776888)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51627593042941651570696149421203629522790702417284511799619115,10127113704334950619196780080748165732237146098005663559216,3723878398533872699523302993457,3763492480676610742041685405234,85080896392746836180663722927338532404,166173297392874088971662289904080105014,3109856503562993133419740081719,20284846164660682256897749648846392,388082455365773622042766906,710933499264811510010241750640038389094733151882442339171912855106,29856974723799454148540266781781580,11062476451648305850140298804033315954339262035,28558900509164714061609924083756629,2971186667128732985183248461399,3723878399419406447471489756761,696978713942564244240671073714558177652314,85080896402675740247755807804422827612,5709671415984737790900041144030294450558185061,2228553225847085064084986801800,305890997725597805096971939,65774666008400620208243514629540372953695333789372,51629088899272223812022240726418925094977387242514993315229380,25962682755250377431154673724075717,6302196416374713326500987662955122881947902858988880834246,459410260233473144847773383,25962722369331634563323470496050888,51629088920224311284798064961786950856798020612302442251333321,286549217377157682893827786,217631590501355115576176331,276870578975884460879654604,291377689027525152066645709,286550103253218785179872974,51629088827436495333933700490871408197306644260386596962873039,305886127208628989461933776,226095694732297583520526033,51629088935190088051066510844192683543812758733579191491407570,217628048294081428417031891,51629088917231155931544375785305804319395072988047092403318484,276870578975950431577321173,124962604629010867034767789058711498454,475134411356838901529587420,494477224470672968324886237,479970114635297418228412126,2357321966164777712659306262241,2099763938070932333387689930466,217625095445777018493775590,28383391770014757469257247921493787404807456394818453837792607059483471591,4050757427734017686340945751784,217631590501317732180831979,217616240936559645824560877,3763492480381300654498920673009,14317775398828328445934272678100154816788115186,696969406425897053925368457537443566366452,24339485793635942417332294083849974,65773283351306615732438163854802411397826469048057,25962752094399687247816815367073530,14604345177679506323814398453493499,493268299551892628330655485,473925486438058561535356670,479970115536131707408887551,493268299623959019535347457,484805818886656615312404227,475134412329739581914754821,119640662023906837129871710303372848902,62276107652728496549742128237635731676267282181225930289622791,3892301108609420022008972750600,14604384796597057030252070629945097,119637497482666045959010526994978975498,119639120253694075939136567565498101515,14604384811106233513545798992408332,478761190094797453211086605,119636361499364767721846686606659038990,119640661905051292370212030625057517327,117293535355608633413934345680133186244617964629777,980096303299369383966520928515253647978258,73923564006241173993436067879358838465117720191777028414156563,119638795695526335664981796457906745108,119640824184120654511830176707556912919,119639607239563780586081959359192444696,1101546943280719807279948755657411263662731735107907354,538826063985430262837595218017481464702457580294254363,119639688319679757180272311075300060956,538814737303128566244176835099339728684386164275130145,960868641677796419308810436709845262122590891366199075,284086703998777223234615845033581510440120349788403140715589300245845160800039,30830530399284500837718460707811112,696982698705854903083654755731474609712947,2080011867345974132076659447647800379879221,980097631310737545210411396608857636745014,538813640909199031662190918670459793536901695446724408,119638795794606275704866649553433800505,538814370544746320924591835565319181115562439838838635,36160005044658189349188727727346377093506772030776078209298307,1709784652054546490447455898440735478755205,696970071039894946382862043457019874258822,3922011667781435754128893980552,34805288373654612761776108930772873,3109834742898240070094595469195,85080896155029703065822422508749238159,65773238728022193288216784146486324707254239997846,10304583293725960485695732975644568,691518242415183113930147204871479351881629,10304702135969731882193322903515045,119639607219756739662440036171584516007,538813640908964915399420491977296791729749521433669554,1137464807385926933781834296249081950866702354422345660,526613085935828875141160834551160611454833901353074343329009676222,51629064268593168044003364540903921173205649148793368332906460,51629064367370948544785752288166725031336321630522778892283903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 39059266743926817422448795574246105501552653594044821955996742113518066789008585142551770810779276834616357699970204515604557120576634963908611776525029129849315552475981978328188808138755917149774488130800577218819431250243098804828247379128281328281141943334384621846187504691926751525856999341960041507608318670641815651144926448159933316385560098292787941447180031742943449434340384171717485591842158060055750432812709520097554327913716111614444582623418207991933759715011725686861035131047230165048381522243560911652045041488852815882524517364249118999909092899352213284336321060658459576166518985659035371678124878532658149519623360290405065394147081726594342667686926467360691244829706631388569072232419530168505100668165162628166367722383369480054337852078551530932845583349087868086235112900027460219605091799231336825237617675253569195012034173377424405973037844904175969164382736777609719855321126596645266326094735306154642103420809663674370460270811924496584993340720548556529011228952245059510369196586017840775344540212801138822674831258961223619854751594406036843680063248753510542775912420119068305698904363639013269911348452437538951016377715717097810496253648956462520111554363853534394683798260005851451772242772957313498085222463968783345180204807734312498861634803601744438283243853416121610445852709561653795503531855449876640268392530674960465341852559583308806621887104341308038232915933317353239761555319073084187374058349777159181575906324910015964166241027643633300630523646438485525561417856893707037922906726151584874808237873016038050273419910113438982215076252349637392612050807709671141005901965852963564660552943939899919791846753856405484281923549963711624968525779434277528198511571401357173592637328833039675651919829589673906681791046025943651733816145547410872987289220650982877827353069336973343572732099889121147080851911885889870666408636355302016129773058285829428363260997171606900481356679236908348227137492903311552788170164036805896830111282713193645650864439613944354100027456678970526259322532566307411201183826883308096847470535866027886805323908629558451572069830398055626327721221736263886944909121391473091536236710337652501374979499630915082788078526571037500222793111883100930594322795010048411611211534058010474014344744169320246648858539435386429467713043743724363172471118277327401045388593258901069749215576128591240269039887609458663063206242505285487591014454888328254561367496039561841670708842157966363693479946293197279585840413406448311765674621384720133638145757692726828896309873536229195125594219283283104899460861982663804169486939252097048512077860737230281038018310925259440216361423041960920945790259485939342552890130837637944126913942717775086767850675183486899424269691924014108299527047185633645259743956703606730717554200094551846139925527295579843460416350611123930330529940606918579559949193489701281538795087291858038655491444387192267659916984135263335590731371161120101928702780623781545966003581863540026518724204458039535167708279669822573365781805248084444052703526787548436177954040962221258332718900199770339126370767436092093682615961422342472788038363531070992442608039079525954902963718920625538194788377913708917230086382791388310139821310114297920310736477599877186629523311630144861215942592460783633038568136331363757)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302376009349751958496504460004959924825809274779642802229,6302196416374713326500994802393021181981286916171351633974,3783299521305050683868794794060,3070215825937757376390993588302,85080734083975371739830841334800855119,304675871025422751275331668,6302196416374713326500994802393021181981286916171351634005,276876482852898336198144087,6302196416374713326500994802393021181981286916171351634009,84413847951072157462176172469394387034,20284826341901213554203838450348123,8028948916631598079066097270030942906126577757,134466179594243419227209799978903594116416489926751,605581836339130690509180043001782248536601096240314704356949766247,244588336937356662952553453684469837928,30505942512520507894598563736072308,85075865770817532749015073057449750646,5709671407341267214128444647007869731202707577,17039479116329532073174800879940835089228738682,85080733578840224238141605502002311292,3783299521305122719464814522497,20284737160649179937807856760139907,33945864616759575326877,7356517403585124640145423518588272825810064078387890696351,36750364191114240077990,232510008790227633708588777997777514416071907437172964522049612911401809916121,960868641677720182098805276151254481801528026271232239,232510008790227633708588757042401439725554654605480579873307978422276925993215,939916554071183450789613711675651329759984493413183745,24339961197672090489566136931365124,1904721992009544775340759269357793398051685348762310746283877803726418494119260451,17243276466639909377332862740784756501050567154378838008121550991718182568586108907819,301056327482821820817912108,12750452033431876881149863651559923698969072435577827367144249911643965543074476577490584275300661,252573928583581989430317104130395091256,34536232493508411928889,28383391727230835485348866168509374142857460800829707294278111700066414909,28382569432400834192942966064181798257017378943826918265696843864069812543,305893211515041628571709763,232510008790227633708588777997777826670039561940435784780077220804331492520260,51629088866347514926231659785126313183544963375706144987066695,3109815400085126236027799712072,3644650234838872595242509939018,361495385285964439492374861,14604384796597057084334857435361615,137389182874357719357150849273313113477868019822931,3464669120166117455193233117519187734647172308246030463756531336655195,2773112635984218767575747277155,301056917940763957074211173,301056475002658631892742502,304675872178458608581357928,31141382964436661776745,19148892559436278196873799185084780,257527765808051205059522926,83565192271795481423543256498042325979466278117701931077415283,276876482798848541182439797,85080896155029703656190343239393259894,1904721992009544775340759269357791205130206996452095905860742099302819340885995895,166168915966501174162496365469445271928,310731275904600404917891452,16949546449180739974310041690228444768930541954,51628990708807206481321827792062252489013323977186087179039107,538813640552152992223173920535117244298148897918726545,217629966953473944232964499,25475914766627096899858909533483412,980097631310717715196650158718582456988054,1372183342788596671615309101191706950775191,3763492480381408793662777602457,122303580680447277030213542717555093916,332936933357536187574174604361130658284764309315291976769529926668554035245476,3070196483124643542324197962149,310731571484851148498284966,264782796915679820830585284,19797969284462788960418717689590213,9318698380650710997255723704930153553809920979194478506438,34536232440704204943815,310731423965038532850397640,217632771273007667896267209,308311357419375963055731146,308311358338121282155590091,51629088788521821898208735473284953794724521613915337922621900,310731571556908742536212941,310731276336945969145459151,310730685608790046212239824,19960248367123705070286678087315921,275661652219459536560632274,2327604145468778777751693439443,249914985616111263758542219343650501076,19148862845247819802967569627492821,310731571556908742536212951,310731571556908742536212952,3464761276858046483086482555124851894064197033435585423878308827673049,285340734711847585269068250,2047290265992487988128943462656512669561307,6302384988815811719564033903444572133668682040829186847216,538814371838494437434214560845561836930007655422800371,628659079673834998362312337291443398517419726474411439576505627135]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1185551386771513717937514456524103860533402055003896926143193594451080044569467692835702185513786097005332239067289742590901913608180695675765506125111118973770942808989034519367380095194518434602630043685350366954806218611638349239375146268413193499787329287413228886823830779275169645575477788839102552403445007295734064535462685455667965164028589428904468517463708977757194003119124786633369437902932210005860346266221406521018543113355545797748865754393872100885985351013124050961092230403799806513796954108584199810827287636393801199223330634611890629222772734872687590937930803707316347656992025301922079946003868256152962445946710838527987530177001088979476568020088555234843258903512510950293111809986260964069528165680312770818615145165294486060910910625779891212491509514184554207648596746493664324230057850962202214149866688550940883888529366967899835375361076630087868338968310769562108116814807973361258148406353749421529803545907729452653371003483432776802498127951626365871325871158598572606210703722094710723333793006808183516202814104815327265446533873097117485361017694558307788411310492512421483182933821185839137098893733182412274234201138873901188755776156033227148260365845479046184656650888967409091408532520369096112896354514071479488837241769571149240533428687371848419140260372049842600385041997321670362758904782135058563020326393704256566302383468120817238296110065762572129692233442625705537688269980445576942902367763160825312725940969952656869926448263248890558975129755551042298898821454790653545884161423223433838810816338810716243972913144744611367014206114331297501612604806673674366455228529937504580962867117254097839500683116163435976317939040313724467699800263935477812934231462539028202501271100519603594755610551206386602935562232512591804910592998676285183670519975117165735769260280944692628619762231950239566583448521442902995497854674001948388364619472284533965427390190519764816719223247640065150380449290790439708920491319264323365389717447212779162272992760069309239882810708007115194005357345903084338662406110516775356665378516533483240743652087037495049970198506243522894777476965130063717784143581160311845626401427210829538691001556844630522901451688382372569451181358274054429185646337969818125478891811433193008374826463249892220646567460895376636212672882421140982067940643499891598505853684003081927827994697885875792781745072032580369535655035901460520513431849682241598782583814500517007827916468450122447247472220220810631235967481309807277859866192380940996214006232702862229303006254583355609348754898124049478601614781337066934985103919341808354227554670077988347844196892121912016957262158001252700198344477091907368812434028017013749570487862793304843557874629497339168922402867932887822214676318552727613862146204205263212839146667861872994857926601539097162710996201918216469662936916754615450319456119158975110982881834679111760310911958628135225382230064746886233297695808240036671438606570760068356415204584452360032385839235763743942498134929016313827794793024541158401102508506743251320757245245204341461158055713158430114862570587168946800628329386436771281853714104939658598571862386046822825487192261765439051878190369908931885906271909701842421061313959958287450439249209867878753793425555462367005516847156695579418)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [538813640909253500768949353799905480010170359780127239,42188434811913253576462347948971298728579105400606587580981403623543157264,696978714916476435574928418217806309274140,422933242207778008569633807665343897589848484833668399503617471022,51627593042941651436722871591467189501008025986822046015730235,422933242207778008569633764077299216392257748884046209760071955006,2931567749578026538715784065600,26043881732821378235887833511899718,1176419674480356013933405616511481376251229203293876809,85080896313535594938471125607463039564,345607658033327192871464980820583109301472654368536631761222089994472795386452,1904776276950208648598277671304362947521740824435132880693626661393164875437355607,32322118764118923653720,5709671412661667801437751461716731398862975580,51629088788521821898208741454810934826845949681040509430051517,760327232340439291197985224319570135528915235547034305,1001910932934224081341218128303715752751810,165508034338052766886671770003363738308,287144239879220356423263423633149571788,310720501114399977167794898,274495966981124239580155813299603092181,91354959432904875553575790194477882066206176457499,769311085983241372863890095575576523675281109910729704,332922135312408407143543466810125917036816640068436472061542354972288987608043,25014589285538741037772556999399446183743009410351256880346926833852230917465551385599]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2114902547701303322481092653150086031751678778158218610804171512473094788438079425199058766205737502078254452036726950981019294675390829443096592207652741732542379160276440377113276745809132110001411834685812563949075021854487757018849229474117625819320870972067115347768144574616000201909409990093078639206973621273610368235409158938966307862390983073589715867868313470834147430887010676172780030264373679345277575952625676833008207787253256899704049581873602445471078198744157385165906760381543594871048205414669868000737084344477976649165140839970675228039364165601934178372510986248240512175021151181516752540844449463270088669169985692898853847146563305275073550920601781458584427304109283000465369226342274644262709679418413045608920512809593496982557231516262788501122912618768917288598647242253758811368682878759454958035419187990634420427621382824347120095693364216653760197041091174822783145432337869983600262831612935056999534380275218896248778193705038408350221747298764279413073666697998648842665714917175992052435746270210846874399544970575052338556770090228495774266961014585622112186528743320160138368677376175838265788323070457247152349834587554753885899420185919915520594839794713665996493021271324031601722363312684496928002081512781349702950762732306453857677443354295888947476775239778835445269757308413547229633319168021307348075124322345720028975270511750227442782661508438973740238377076903576807191974198894517290502645481444909708497381169679274791657693070393872846183039267778432723633527154435235872425783339107977837545155154889459608647253054398153279565465977090445341236646375585080318811204236500504406501113094719552341260825477569332824949917521973698519915592591152940120939846901558881689494166275486602647944064636471825509894141492260737575190675126573079554958718804575896911216121949664866137416874850662519196054680373692324043090704536346355162476827183259930823677298754115372418948876133036770505273709265853436618503726418532975612660236189691755811784156149061171502603976858595162815779421339919667846567766133348992168805894099054594157745350440378853015121928427022915610801117577196815692882737567739843010596916158565420652727789665132551822998198497257017957115819739089242696017007665354060430679367631494030907479525278372969441248258195244763937684631330813197880399124266022649048120595085414047762930043287051345638158952986999027044290913723950748493162073296721940054538851220544012935886207310745095995119888004835368408532009861131980757588924777558157579144218881361015962542741054358674715719698222961820299405728500614637919285507445958802878128849274324248179307597562376578074292023703201876162237607996611252510679644263754370425317535485236658645273951271850749765300178575237413534209089319903275228663607961000032816824639294472216725124147778228209194625734491498468424487676346112642143971420530132690500935094582975939476001849472159635176918560786179686838)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769311085983241370862665275084658860890419369981424661,28383351330094756792340408210999114574775522468960086410545392467762394134,6302196416374713310164775594758506803960114081544228746264,84765979071704580283025605878266959728431327096614263146546326346330386644177594412768140286908511334,769311085983241370862665275088285785977283234919003349,3464769497952958312437463447310638684399366802071765740037359707010264,3464739878871000108476156503266589801948679569735185751152049762776281,3783298312083993015092241741018,1238070617589743128306196067547,37044431188388063360220,36750364147119279453406,230932431118505036459160799,310730684798023366029751521,310731276336945972903556322,288967363713921182607226083,310730685608790049970336996,20284846157406093961216479318389990,310731128312659809039594727,6302196416374713310121575684895497038090740352084043609322,6302196416374713310106953933493525388414315476687625368811,6302196416374713310106953933493525388414315476687088366828,51627593042941651436733748666266097780563491872057319312241901,51627593042941651436733749995818612119137791502647535613162734,769311085983241370862665275084658860890419370786731247,6302196416374713310128221824874421617455259387386519270640,51627593042941651436570413130144047318101072060490070570743025,6302196416374713310124234140887066869836547966204604429554,3464669120166117446203170412509656006909681173261658055534571967919347,42187652886250576425747409787343312401144073567798134132837201890402678004,526613085935828875141026877623497240989019104345626671177238361333,3464669120166117446203536456914122099204251263464315337130393289405686,526613085935828875141026877591595525641843548321578431176095085815,422933242207778008569722967079361230236008350486491934533222315256,64283823966775985734988632523373121211392651316290223820682489,51627593042941651436733768605172812384789225519337957548274939,3464669120166117446203170546314127198093420022475967691422541980546300,5149772746667979978789969649265559084281296166327371982903526437074174,3464669120166117446203536546144325482680379291393632524492413105648895,28382569432400834119299370655754112083033881762368008117804533776839914752,5149772746667979978789969649265561078934586227847248155572006909031682,526613085935828875141026877591595525681458838947324145361493079299,47710020521763044878727822489708065469811321083050249256695465863854077190,422933242207778008569723032423544889024580204501195109986774988048,5149859971466134817596119358806556688781486033798041353554463694959890,91354825628434349714041193250821965510461877794071,6302196416374713310146170946106987014359030581233827362072,15254224197877745934690625955181920,64484691222308359519431373127749973271647176137085165706851839]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6601819070901514170323686560046960082295921778305371950627276898518387575638437542466276307530071696380167794386382185099919305281024279045357211136532892037355023685885781443758489677651446313726705250824343899316227654699316189312342503470017724080515927665079117642061739140903343682054489461822703253345411162250350519950199862638196786235156966445611139739926907064699208977778036236180693517989214310712432926450950139330179936784995645891799316915652293029256985416571828609395525494991993507460161419130719392579851396087594305806748543891726353740737238009266385889869908515636337882009303427905430863312371062485325724103903134963606530065185214036612357915021257462350097998485417216304553306386976570829288456810339892319436728767633426481669608243328589253526344601404832449567749102925315796370583826397724100462979933631664817865120970194383368345349848341233703660595008390829897727673137095494473096902802012823189182686704393744231778315032495669919240505257965062567282889489075052194752820088958573135001210190852782841379491134849985515473052605589708673302300629270669848694593814699146853985909632463270921070082377053230527481394780086723997180854930875569288819921768522374245901350758751211163121036074272897547151585932305058643968581597614450513741550151031838143272436820957176373931566291704895820832000886231744241604756717672610514480674634797744149665929085260206648764127960381537598023767706329458834057338055478653076822881581401783765392847996801188544018942829696806527360827712592622422201134670216057182863663520926989460104731558743896655508889749784219344261703188812833312593482744796388485658482256206014671528808456980633412509461549385581837429504933937851731240663249128969244359100803441939792625100915900225110708087090895913705302027394390371801740249312713848421030260725705441829243255663905284910562302912262434659634355306655448562884510134559264015762326680177406840732518717836089268441305561816166140811315487485198124449977169063731356199747271362779158408506106347071725078832988006796671397100810386209209019267740410482209045101595746843162296006611855559555675667231825078826055090777370341777692594261393917259081461532990417889208539248266250952721605988184079670346286084271990544714323436904986203885633990310442392930692803352578060166332457274450064288804003515861015225919585909892574318370210742201186698309636536720661110989565121875885639652675380574800961869227781864296434176604576219961199306255247097599062679846666819360261787155362233878734825907831135131804444143971016111320037166251463472862205661940279924703178781196852558865569720284294621508152778702170837056804236195977757002405508803512581388594316789002590614492862046798017581237066006667264314846498647101633470644364324766568825580446195468534743256315646266217106217834393517297319801495500833377034112867216960172867125278458591272446172309028086864452752301198796887196651215072382050695583237458508587108453793556932315638836779593623922688256390659217923307086522928342461048684290010769824443474785014523835530513223196)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93910044675688643904133944712482771104787520731088]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 465 s19 13824 (Replay.Compact.unpack 465 13824 209482512007769253142815139247004942556137333485691046890725237100783230451286099582341244267465522457308122267454307248606015339493141818756222705529720825833842077908033945853895681466986230744139813019706080362574451460459863204380825275126017971882230862150515111536293105352060612243239783987071749119316706605377807482767425909594793708292887899968265618111494522158319543382379673598429737281619818852832042368139605856756722007990722867861399591173497380466548468448020233520426636567336644321575174369033348080506106096462849080385926757304944345877789610021708292303840458941647673829090213830989103739511051756762644616378831069474914698296527307271106913697861441369530321167529838984644542700335807821303521560857309328411479505794438212779107325467606863216762889741242337694139730631284452809207991662854744178016387274264505696851915507387272098778188358044308213972313222860758455399982231208908100633559045564468022094587740313292921107998065406613135506707334805445261170924648910674630617781487388090985663146371942656088675495209139490674085511245418000241697173602152201541684379020379697848862466663856491242033635142871860734027448621729166178531263091850882255211133525916272413733528745240673465828656013856924051247759813429494483362396523353691498216331085506369525655373756567248484079020501465013602990766075254891274012736494491947663564388408259122627273078544417062702048576287502773366606560482019334982595816087553953239650759059249197832145550137055531228609692482686888276033978072612817665740836532854470952043830743480852055394051930766151559610429476207482817870006388160696225573986214503448978867308317681299421580185111195732042406992909499767708679166898524533810813517613040605414175172108332912386374573898007164608647994524078531026329133098389600329561005364833140093135704205880931538021515846911386976417719820539292760404319391305044965525831232308852825718674417977064056897549103017913689284704353206641420644716399674958180054774027627885451873262893333620967741922057321208245614135047695183652303169258223339997378006001006746833785568109274791751120693415972880519626268365879041116637000369203507052832273425551388226557103940868241218284758256570339687981896729898300713575170453326069935748413848847631401479271288433128378613111334035303965127794529852485255306930124087115698165199483812528055302674042363171073769066303512462320210980540098297239172367716232428083698752072841156211904698484745257294460703439636940525488240558004907315206758310888707171030019266505287455717)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734230558169767000731922012276343022002610985798467584 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 14288
  rw [show get s20 14288 = 231584178474632390853426734230558169767000731922012276343022002610985798467584 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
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
  have bit8 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426734230558169767000731922012276343022002610985798467584 : Nat).testBit i → i=29 ∨ i=41 ∨ i=52 ∨ i=55 ∨ i=56 ∨ i=62 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734230558169767000731922012276343022002610985798467584 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734230558169767000731922012276343022002610985798467584 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734230558169767000731922012276343022002610985798467584 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=52 ∨ i.val=55 ∨ i.val=56 ∨ i.val=62 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
